#!/usr/bin/env python3
"""Build and audit the supplied fixed-return components on pinned Lean 4.36.

Python 3.11+ is required.  This verifier does not install dependencies or
change the pin.  Use a normal Lean 4.36 installation and the exact Lake
manifest, then retrieve Mathlib's matching cache before running it.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "Trexagon"
PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
NEW_MODULES = ["ThreePiercingChamber", "ThreePiercingTransverse"] + [
    "Intrexagon.FixedReturn." + path.stem
    for path in sorted((PROJECT / "Intrexagon/FixedReturn").glob("*.lean"))
]
PROTECTED_SOURCE_HASHES = {
    "Trefoil/Statement.lean": "2eb334de7e177eabeaca722a89af89b5a73e9ca8b85a50badb635bdaf85a47d4",
    "Trefoil/Ambient.lean": "71dc2296fd987845b96164a64565ae809d086bc9be4d90b406cc1c96b649a707",
}
COMPLETE_ENDPOINTS = [
    "Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted",
    "Trefoil.FixedReturn.mainClaim",
]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_snapshot() -> dict[str, str]:
    files = [p for p in PROJECT.rglob("*.lean") if ".lake" not in p.relative_to(PROJECT).parts]
    files += [PROJECT / name for name in ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]]
    return {str(p.relative_to(PROJECT)): digest(p) for p in sorted(files)}


def import_closure(module: str) -> tuple[list[str], list[str]]:
    queue, local, external = [module], set(), set()
    while queue:
        name = queue.pop()
        if name in local or name in external:
            continue
        path = PROJECT / (name.replace(".", "/") + ".lean")
        if not path.is_file():
            external.add(name)
            continue
        local.add(name)
        for line in path.read_text().splitlines():
            words = line.split("--", 1)[0].strip().split()
            if words and words[0] == "import":
                queue.extend(w for w in words[1:] if not w.startswith("--"))
            elif len(words) > 1 and words[:2] == ["public", "import"]:
                queue.extend(w for w in words[2:] if not w.startswith("--"))
    return sorted(local), sorted(external)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path,
                        help="Directory containing the stock Lean 4.36 lean and lake binaries")
    parser.add_argument("--output", type=Path, default=ROOT / "verification_run")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    for name in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"]:
        env.pop(name, None)
    if args.lean_bin:
        env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env.get("PATH", "")
    env.setdefault("LEAN_NUM_THREADS", "4")
    lake, lean = shutil.which("lake", path=env["PATH"]), shutil.which("lean", path=env["PATH"])
    if not lake or not lean:
        parser.error("Lean 4.36 lean and lake must be available on PATH or through --lean-bin")
    verdict = {
        "status": "RUNNING", "started_unix": time.time(), "commands": [],
        "scope": "Selected new/ported modules, their imported project closure, and compiled declaration audit",
        "whole_fixed_return_theorem_completed": False,
        "external_compiled_dependencies": "Mathlib/community package cache reused; not rebuilt from source",
        "build_mode": "Lake dependency-aware build, followed by checked-declaration audit and controls",
    }

    def run(label: str, command: list[str], expect_success: bool = True) -> subprocess.CompletedProcess:
        start = time.time()
        result = subprocess.run(command, cwd=PROJECT, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        log = output / f"{label}.log"
        log.write_text(result.stdout)
        verdict["commands"].append({"label": label, "command": command,
                                    "exit_code": result.returncode,
                                    "elapsed_seconds": time.time()-start, "log": log.name,
                                    "log_sha256": digest(log)})
        print(f"{label}: exit {result.returncode}, {time.time()-start:.1f}s", flush=True)
        if expect_success and result.returncode:
            raise RuntimeError(f"{label} failed; see {log}")
        return result

    try:
        version = run("compiler-version", [lean, "--version"]).stdout.strip()
        if not version.startswith("Lean (version 4.36.0,"):
            raise RuntimeError(f"Incorrect compiler: {version}")
        verdict["compiler"] = version
        run("lake-version", [lake, "--version"])
        config = tomllib.loads((PROJECT / "lakefile.toml").read_text())
        manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        if mathlib["rev"] != PIN:
            raise RuntimeError("The Mathlib manifest revision differs from the required pin")
        if (PROJECT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
            raise RuntimeError("The toolchain file differs from Lean 4.36.0")
        verdict["mathlib_revision"] = PIN
        for name, expected in PROTECTED_SOURCE_HASHES.items():
            if digest(PROJECT / name) != expected:
                raise RuntimeError(f"Protected public definition source changed: {name}")
        verdict["protected_public_sources"] = PROTECTED_SOURCE_HASHES
        before = source_snapshot()
        run("build", [lake, "build", "+Intrexagon.FixedReturn:olean"])
        local, external = import_closure("Intrexagon.FixedReturn")
        missing_imports = sorted(set(NEW_MODULES) - set(local))
        if missing_imports:
            raise RuntimeError("New mathematical modules omitted from the aggregate import: "
                               + ", ".join(missing_imports))
        source_identities = []
        for package in manifest["packages"]:
            if package.get("type") != "git":
                raise RuntimeError(f"Unexpected non-Git dependency {package['name']}")
            checkout = PROJECT / ".lake/packages" / package["name"]
            observed = run("source-" + package["name"],
                           ["git", "-C", str(checkout), "rev-parse", "HEAD"]).stdout.strip()
            if observed != package["rev"]:
                raise RuntimeError(f"Dependency revision mismatch: {package['name']}")
            status = run("source-status-" + package["name"],
                         ["git", "-C", str(checkout), "status", "--porcelain"]).stdout.strip()
            if status:
                raise RuntimeError(f"Dependency has local changes: {package['name']}")
            source_identities.append({"name": package["name"], "revision": observed, "clean": True})
        verdict["dependency_sources"] = source_identities
        flags = config.get("moreLeanArgs", [])
        audit = run("declaration-audit", [lake, "env", "lean", *flags,
                                          "verification/FixedReturnAudit.lean"])
        if "FIXED_RETURN_AUDIT_PASS" not in audit.stdout:
            raise RuntimeError("The declaration audit did not emit its completion marker")
        marker = "FIXED_RETURN_AUDIT_JSON: "
        summaries = [json.loads(line[len(marker):]) for line in audit.stdout.splitlines()
                     if line.startswith(marker)]
        if len(summaries) != 1:
            raise RuntimeError("Expected exactly one machine-readable checked audit summary")
        checked_audit = summaries[0]
        audited_modules = {entry["module"] for entry in checked_audit["modules"]}
        if audited_modules != set(NEW_MODULES):
            raise RuntimeError("Checked audit coverage differs from the complete source inventory: "
                               f"missing={sorted(set(NEW_MODULES) - audited_modules)}, "
                               f"unexpected={sorted(audited_modules - set(NEW_MODULES))}")
        if checked_audit["status"] != "CHECKED_DECLARATION_AND_DEPENDENCY_AUDIT_PASS":
            raise RuntimeError("Checked audit summary did not report success")
        checked_endpoints = {entry["name"] for entry in checked_audit["endpoint_checks"]}
        if not set(COMPLETE_ENDPOINTS) <= checked_endpoints:
            raise RuntimeError("The complete fixed-return endpoints were not audited")
        (output / "checked-declaration-audit.json").write_text(
            json.dumps(checked_audit, indent=2, ensure_ascii=False) + "\n")
        verdict["checked_audit"] = {
            "file": "checked-declaration-audit.json",
            "sha256": digest(output / "checked-declaration-audit.json"),
            "complete_source_inventory_covered": True,
            **{key: checked_audit[key] for key in [
                "module_count", "new_declaration_count", "public_theorem_count",
                "dependency_constant_count", "project_dependency_module_count", "axioms",
                "new_axioms", "new_unsafe", "new_partial", "forbidden_dependencies"]},
            "endpoint_check_count": len(checked_audit["endpoint_checks"]),
            "weak_plane_endpoint_check_count": sum(
                item["excludes_global_goodcut"] for item in checked_audit["endpoint_checks"]),
        }
        run("positive-control", [lake, "env", "lean", *flags,
                                 "verification/FixedReturnPositive.lean"])
        bad = run("negative-control", [lake, "env", "lean", *flags,
                                        "verification/FixedReturnNegative.lean"], False)
        if bad.returncode == 0 or "Type mismatch" not in bad.stdout or "True" not in bad.stdout:
            raise RuntimeError("The invalid proof control was not rejected for the intended type mismatch")
        if "unknown module" in bad.stdout.lower() or "object file" in bad.stdout.lower():
            raise RuntimeError("The negative control failed because an import was unavailable")
        after = source_snapshot()
        if before != after:
            raise RuntimeError("Project source files changed during verification")
        objects = {}
        for module in local:
            path = PROJECT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
            if not path.is_file():
                raise RuntimeError(f"Missing compiled project dependency: {module}")
            objects[module] = digest(path)
        verdict.update({"status": "PASS", "source_sha256": after,
                        "whole_fixed_return_theorem_completed": True,
                        "complete_endpoints": COMPLETE_ENDPOINTS,
                        "public_statement": "Trefoil.MainClaim",
                        "project_import_modules": local, "external_import_roots": external,
                        "project_olean_sha256": objects,
                        "new_and_ported_modules": NEW_MODULES,
                        "new_and_ported_source_lines": {
                            module: len((PROJECT/(module.replace('.', '/')+'.lean')).read_text().splitlines())
                            for module in NEW_MODULES}})
    except Exception as error:
        verdict.update({"status": "FAIL", "failure": str(error)})
        print(str(error), file=sys.stderr)
    verdict["elapsed_seconds"] = time.time() - verdict["started_unix"]
    (output / "verification-result.json").write_text(json.dumps(verdict, indent=2, ensure_ascii=False))
    print(verdict["status"], flush=True)
    return 0 if verdict["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
