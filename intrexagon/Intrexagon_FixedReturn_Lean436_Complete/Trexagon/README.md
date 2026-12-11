# Trexagon — Lean 4.36.0

This is the complete project converted from Lean 4.19.0 to Lean 4.36.0.
All 980 original Lean source files are included, together with the proved
`TrexagonCompat.lean` compatibility module. The theorem statements are preserved.

## Versions

- Lean: `leanprover/lean4:v4.36.0`
- mathlib: `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- All dependencies are pinned in `lake-manifest.json`.

## Build and audit

With Git and Lean's elan toolchain manager installed, open a terminal in this
`Trexagon` directory and run:

```sh
lake exe cache get
lake build +TrexagonDirectManuscript:olean
lake env lean verification/Audit.lean
```

The `lean-toolchain` file selects Lean 4.36.0. Keep the included Lake configuration
and manifest: they contain the pinned dependencies and elaboration options used
for verification. The compatibility options affect elaboration; the resulting
proofs are checked by the Lean 4.36.0 kernel.

The archive contains sources and configuration. Lean, dependency downloads,
and generated build caches are installed locally by the commands above.

## Verified result

The full endpoint build completed successfully: all 981 project proof modules
compiled. The three final theorems are:

- `Trefoil.OneHole.Extraction.DirectAligned.direct_main_claim`
- `Trefoil.OneHole.Extraction.DirectAligned.direct_circle_claim`
- `Trefoil.OneHole.Extraction.DirectAligned.direct_manuscript_claim`

Each depends only on Lean's standard `propext`, `Classical.choice`, and
`Quot.sound` axioms. No `sorryAx` or custom axioms occur in these dependencies.
The project source scan found no `sorry`, `admit`, or `axiom` declarations.

The exact audit output, theorem statements, build result, and source checksums
are included in `verification/`. Deprecation and style warnings remain; the
build and audit finish without errors.
