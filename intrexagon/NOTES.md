# Intrexagons in analytic knots: fixed-return proof

## Start here

- `Manuscript/Inscribed_Trefoils.pdf`: ten-page standalone hand proof with the revised introductory outline.
- `Manuscript/Inscribed_Trefoils.tex`: complete LaTeX source, including the TikZ figure. Compile twice with XeLaTeX.
- `Intrexagon_FixedReturn_Lean436_Complete/README.md`: Lean build and verification instructions.
- `Intrexagon_FixedReturn_Lean436_Complete/FIXED_RETURN_COMPLETION_REPORT.md`: detailed proof correspondence and verification scope.
- `Intrexagon_FixedReturn_Lean436_Complete/evidence_round3_final/verification-result.json`: saved PASS record.
- `Intrexagon_FixedReturn_Lean436_Complete/Trexagon/Intrexagon/FixedReturn/Conclusion.lean`: final theorem.
- `Provenance/Analytic_Intrexagon_Return_With_Outline.pdf`: exact original uploaded ten-page manuscript used in the formalization task.

## Theorem

Every nontrivial regular real-analytic knot in three-space contains six distinct points, in their cyclic order, whose consecutive straight segments form an embedded trefoil or its mirror.

The archived Lean 4.36.0 release proves `Trefoil.FixedReturn.mainClaim : Trefoil.MainClaim` without additional geometric assumptions. Its saved recursive audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The complete Lean project files and saved evidence are included without modification; the archive was not recompiled for this packaging task.

## Manuscript provenance and correspondence

The revised-outline PDF was available for text inspection but not raw-byte retrieval. The included principal manuscript was rebuilt from the available hand-proof LaTeX source with the revised outline transcribed from that inspected document. It is a fresh typeset copy, not a byte-identical copy of the inaccessible revised PDF. The mathematical body was checked against the original uploaded manuscript; extracted text agrees apart from typesetting/extraction differences. The exact uploaded original is retained under `Provenance/`.

The formalization follows the fixed-return construction, including the anchored plane condition in the local comparison. It reuses previously verified stronger preparation results and a transverse displacement preserving the private height rather than requiring a perpendicular direction. Thus the final theorem is verified, and the principal proof strategy is implemented, but this is not a line-by-line verification of the prose. The completion report explains these differences.

## Reproduce

The Lean release pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In the included Lean directory, follow its README. The original build reused pinned community-package compiled caches; the entire Mathlib library was not rebuilt. No compiler or compiled cache is shipped in this bundle.

The original Lean archive SHA-256: `9682b138d031e55e4e7e7eaecf417593c44460febf644f538d862af1a03377fa`.
`SHA256SUMS.txt` records the hashes of every payload file in this combined bundle (excluding itself).
