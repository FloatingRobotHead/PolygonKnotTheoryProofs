"""Run the checked-declaration audit without changing any mathematical source."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import tomllib


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--label", required=True)
    args = parser.parse_args()
    if not args.label or any(c not in "abcdefghijklmnopqrstuvwxyz0123456789-_" for c in args.label):
        parser.error("label must use lowercase letters, digits, hyphens, or underscores")
    evidence = Path(__file__).resolve().parent
    project = evidence.parent / "Trexagon"
    runtime = evidence.parent / "environment/runtime/lean-4.36.0-linux"
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        env.pop(key, None)
    env["PATH"] = str(runtime / "bin") + os.pathsep + env["PATH"]
    flags = tomllib.loads((project / "lakefile.toml").read_text())["moreLeanArgs"]
    command = [str(runtime / "bin/lake"), "env", "lean", *flags,
               "verification/FixedReturnAudit.lean"]
    log = evidence / f"audit-{args.label}.log"
    result_file = evidence / f"audit-{args.label}.json"
    if log.exists() or result_file.exists():
        parser.error("refusing to overwrite a prior audit evidence record")
    sources = [project / "verification/FixedReturnAudit.lean",
               project / "ThreePiercingChamber.lean",
               project / "ThreePiercingTransverse.lean",
               *sorted((project / "Intrexagon/FixedReturn").glob("*.lean"))]
    hashes_before = {str(p.relative_to(project)): hashlib.sha256(p.read_bytes()).hexdigest()
                     for p in sources}
    started = time.monotonic()
    with log.open("w") as output:
        process = subprocess.run(command, cwd=project, env=env,
                                 stdout=output, stderr=subprocess.STDOUT)
    record = {"command": command, "cwd": str(project), "exit_code": process.returncode,
              "elapsed_seconds": round(time.monotonic() - started, 3), "log": str(log),
              "source_hashes": hashes_before}
    hashes_after = {str(p.relative_to(project)): hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in sources}
    record["sources_unchanged_during_run"] = hashes_before == hashes_after
    marker = "FIXED_RETURN_AUDIT_JSON: "
    output_text = log.read_text()
    summaries = [json.loads(line[len(marker):]) for line in output_text.splitlines()
                 if line.startswith(marker)]
    if len(summaries) == 1:
        record["audit"] = summaries[0]
    record["summary_count"] = len(summaries)
    result_file.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({k: v for k, v in record.items()
                      if k not in ("audit", "source_hashes")}, indent=2))
    if "audit" in record:
        keys = {"status", "module_count", "new_declaration_count", "public_theorem_count",
                "dependency_constant_count", "axioms", "new_axioms", "new_unsafe",
                "new_partial", "forbidden_dependencies", "project_dependency_module_count"}
        print(json.dumps({k: v for k, v in record["audit"].items() if k in keys}, indent=2))
    else:
        lines = output_text.splitlines()
        for index, line in enumerate(lines):
            if "error:" in line:
                print("\n".join(lines[index:index + 6]))
        print("\n".join(output_text.splitlines()[-70:]))
    if process.returncode:
        return process.returncode
    return 0 if len(summaries) == 1 and record["sources_unchanged_during_run"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
