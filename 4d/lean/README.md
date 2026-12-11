# 4d Lean proof — freshly checked November 27, 2026

Start with `IntrinsicEndpoint.lean`, theorem
`KnotRemanence.Oriented.SpatialOrderAudit.manuscript_from_immersions`.
`ClassicalTameEndpoint.lean` gives the formulation on oriented tame knot types.
`OrientedRemanence.lean` supplies the underlying 4d theorem and proved common-weight bridge.
The proof and its local dependencies are included as Lean source files.

## Compile

Install Lean/Lake through elan, then run from this directory:

```sh
lake exe cache get
lake build Main
lake env lean Main.lean
```

These commands were run successfully on this source package on November 27, 2026.
The toolchain is pinned to Lean 4.36.0 and Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the dependency manifest is included.
External Lake dependencies must be downloaded or already cached.

Additional audit modules also compiled successfully:

```sh
lake build DoublePoints OrderControls LocalizationChecks
```

## Fresh verification

- The complete source build and Main.lean check passed.
- Both final formulations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- Lean4Lean checked 54,570 declarations in the full proof export successfully.
- Nanoda 0.4.17 checked 56,758 declarations with no errors, permitting only those three axioms.
- Re-exporting the theorem from the new source build reproduced the independently checked
  440,824,584-byte proof exactly (SHA-256 below).
- All delivered mathematical Lean source files remain byte-for-byte unchanged.

Proof SHA-256:
`b3bfc4d2edd42ccfdf7617ded08e97c1f6b01b7400d60db3da8790b958463146`

See `Fresh_checks/Verdict.json` and the accompanying fresh transcripts.
Older verification records are retained separately in `Recorded_checks`.
Compiler deprecation and style warnings do not prevent successful compilation.
Older one-hole source snapshots are excluded.
