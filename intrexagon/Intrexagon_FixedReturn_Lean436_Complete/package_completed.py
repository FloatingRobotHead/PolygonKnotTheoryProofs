#!/usr/bin/env python3
"""Package the completed fixed-return proof and its exact verified sources."""
from pathlib import Path
import hashlib
import json
import re
import shutil
import zipfile

ROOT = Path(__file__).resolve().parent
WORKSPACE = ROOT.parent.parent
PROJECT = ROOT / "Trexagon"
OUT = WORKSPACE / "output"
NAME = "Intrexagon_FixedReturn_Lean436_Complete"
DEST = OUT / NAME
FINAL = ROOT / "evidence_round3_final"
REPORT = "FIXED_RETURN_COMPLETION_REPORT.md"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def copy(source: Path, target: Path) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)


def main() -> None:
    verdict = json.loads((FINAL / "verification-result.json").read_text())
    audit = json.loads((FINAL / "checked-declaration-audit.json").read_text())
    assert verdict["status"] == "PASS"
    assert verdict["whole_fixed_return_theorem_completed"] is True
    assert verdict["public_statement"] == "Trefoil.MainClaim"
    assert audit["status"] == "CHECKED_DECLARATION_AND_DEPENDENCY_AUDIT_PASS"
    assert verdict["checked_audit"]["complete_source_inventory_covered"]
    previous = json.loads((ROOT / "evidence_round2_final/checked-declaration-audit.json").read_text())
    current_checks = {entry["name"]: entry for entry in audit["endpoint_checks"]}
    for old in previous["endpoint_checks"]:
        new = current_checks[old["name"]]
        assert old["excludes_global_goodcut"] == new["excludes_global_goodcut"], old["name"]
        old_targets = {path.split(" -> ")[-1] for path in old["required_paths"]}
        new_targets = {path.split(" -> ")[-1] for path in new["required_paths"]}
        assert old_targets <= new_targets, old["name"]
    assert set(previous["forbidden_names"]) <= set(audit["forbidden_names"])
    comparison = json.loads((ROOT / "evidence_round3/final-source-comparison.json").read_text())
    assert not comparison["baseline_comparison"]["changed"]
    assert not comparison["baseline_comparison"]["missing"]
    for entry in comparison["baseline_comparison"]["files"]:
        assert sha(PROJECT / entry["file"]) == entry["baseline_sha256"], entry["file"]
    for relative, expected in verdict["source_sha256"].items():
        assert sha(PROJECT / relative) == expected, relative
    assert "<!-- FINAL_" not in (ROOT / REPORT).read_text()
    assert not DEST.exists(), f"Refusing to replace existing package: {DEST}"
    DEST.mkdir(parents=True)
    copy(ROOT / "README_COMPLETED.md", DEST / "README.md")
    for name in [REPORT, "FIXED_RETURN_CONTINUATION_STATUS.md", "FIXED_RETURN_STATUS.md",
                 "verify_fixed_return.py", "build_target.py", "package_completed.py"]:
        copy(ROOT / name, DEST / name)
    for relative in verdict["source_sha256"]:
        copy(PROJECT / relative, DEST / "Trexagon" / relative)
    copy(PROJECT / "README.md", DEST / "Trexagon/README.md")
    for directory in ["evidence", "evidence_fixed_return", "evidence_final", "evidence_round2",
                      "evidence_round2_final", "evidence_round3", "evidence_round3_final", "verification"]:
        for source in sorted((ROOT / directory).rglob("*")):
            if source.is_file() and "__pycache__" not in source.parts:
                assert source.stat().st_size < 20_000_000, source
                copy(source, DEST / source.relative_to(ROOT))
    for source in sorted((ROOT / "environment").iterdir()):
        if source.is_file() and source.stat().st_size < 5_000_000:
            copy(source, DEST / "environment" / source.name)
    references = [
        (WORKSPACE / "upload/Analytic_Intrexagon_Return_With_Outline.pdf", "reference/Analytic_Intrexagon_Return_With_Outline.pdf"),
        (WORKSPACE / "tmp/formalization_audit/manuscript.txt", "reference/manuscript.txt"),
    ]
    for source, target in references:
        if source.is_file():
            copy(source, DEST / target)
    for relative, expected in verdict["source_sha256"].items():
        assert sha(DEST / "Trexagon" / relative) == expected, relative
    manifest = {
        "package": NAME,
        "verification_status": "PASS",
        "whole_fixed_return_theorem_completed": True,
        "public_statement": verdict["public_statement"],
        "complete_endpoints": verdict["complete_endpoints"],
        "compiler": verdict["compiler"],
        "mathlib_revision": verdict["mathlib_revision"],
        "verification_file": "evidence_round3_final/verification-result.json",
        "verification_sha256": sha(FINAL / "verification-result.json"),
        "all_verified_project_sources_match": True,
        "preserved_prior_endpoint_checks": len(previous["endpoint_checks"]),
        "preserved_original_lean_files": comparison["baseline_comparison"]["byte_identical"],
        "excluded_bulk_artifacts": ["Lean runtime", "compiled Mathlib cache", "Lake build objects"],
        "files": [{"path": str(p.relative_to(DEST)), "bytes": p.stat().st_size, "sha256": sha(p)}
                  for p in sorted(DEST.rglob("*")) if p.is_file()],
    }
    (DEST / "PACKAGE_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    archive = OUT / (NAME + ".zip")
    assert not archive.exists(), archive
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(DEST.rglob("*")):
            if p.is_file():
                z.write(p, str(Path(NAME) / p.relative_to(DEST)))
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for relative, expected in verdict["source_sha256"].items():
            data = z.read(str(Path(NAME) / "Trexagon" / relative))
            assert hashlib.sha256(data).hexdigest() == expected, relative
    report = OUT / (NAME + "_Report.md")
    report_text = (DEST / REPORT).read_text()

    def absolute_link(match: re.Match) -> str:
        label, target = match.group(1), match.group(2)
        if ":" in target or target.startswith("#"):
            return match.group(0)
        resolved = (DEST / target).resolve()
        assert resolved.exists(), resolved
        return f"[{label}](sandbox:{resolved})"

    report.write_text(re.sub(r"\[([^\]]+)\]\(([^)]+)\)", absolute_link, report_text))
    standalone_verdict = OUT / (NAME + "_Verification.json")
    copy(FINAL / "verification-result.json", standalone_verdict)
    deliverables = [archive, report, standalone_verdict]
    receipt = {
        "source_package_verified": True,
        "whole_fixed_return_theorem_completed": True,
        "zip_crc_check": "PASS",
        "verified_project_source_files": len(verdict["source_sha256"]),
        "preserved_prior_endpoint_checks": len(previous["endpoint_checks"]),
        "package_file_count": len(manifest["files"]) + 1,
        "deliverables": [{"path": str(p), "bytes": p.stat().st_size, "sha256": sha(p)}
                         for p in deliverables],
    }
    receipt_path = OUT / (NAME + "_Package_Receipt.json")
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
