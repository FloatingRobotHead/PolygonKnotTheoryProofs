# Analytic intrexagon: completed fixed-return proof

The final declaration is `Trefoil.FixedReturn.mainClaim : Trefoil.MainClaim`.
It proves the original project statement from an arbitrary `AnalyticKnot`
and the assumption that its image is not ambient isotopic to the round circle.
The original definitions of the knot, ambient isotopy, and inscribed trefoil
hexagon are unchanged.

## Entry points

- [Complete proof](Trexagon/Intrexagon/FixedReturn/Conclusion.lean)
- [Aggregate import](Trexagon/Intrexagon/FixedReturn.lean)
- [Completion report](FIXED_RETURN_COMPLETION_REPORT.md)
- [Final verification result](evidence_round3_final/verification-result.json)
- [Checked declaration and dependency audit](evidence_round3_final/checked-declaration-audit.json)

```lean
import Intrexagon.FixedReturn

open Trefoil Set

example (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve)) :
    HasTrefoilHexagon K :=
  FixedReturn.hasTrefoilHexagon_of_knotted K knotted

example : MainClaim := FixedReturn.mainClaim
```

## Reproduce the build

Use stock Lean **4.36.0** and the exact included Lake manifest. The Mathlib
revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

From the `Trexagon` directory, use the ordinary pinned Lake workflow:

```bash
lake exe cache get
lake build +Intrexagon.FixedReturn:olean
```

Then, from the package root, run the full verifier with Python 3.11 or newer:

```bash
python verify_fixed_return.py --output verification_local
```

If Lean and Lake are not on `PATH`, supply `--lean-bin /absolute/path/to/lean/bin`.
The verifier checks the compiler and manifest, clean dependency revisions,
the aggregate build, all new checked declarations and their actual proof
dependencies, explicit endpoint dependency paths, the original public
definition hashes, a valid positive control, an intentionally invalid
negative control, and stable project source hashes throughout the run.
It rejects a changed pin rather than silently updating it.

The archive contains project sources and verification evidence. Lean binaries,
community package checkouts, the Mathlib cache, and compiled Lake objects
are excluded. The recorded verification reused the matching external cache;
it was not a fresh compilation of all of Mathlib from source.

Earlier status reports and earlier evidence are retained as history. The
completion report and `evidence_round3_final` describe this release.
