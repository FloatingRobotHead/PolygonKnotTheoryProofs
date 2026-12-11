# 4d-vertex theorem

Let γ: S¹ → ℝ³ be a regular real-analytic embedded knot. Let v be a Vassiliev invariant of oriented knots of order at most d ≥ 1, with values in an abelian group. Write U for the unknot. If v(γ) ≠ v(U), then γ contains an embedded cyclic polygon P with at most 4d vertices and v(P) ≠ v(U).

In particular, P is knotted. Its vertices can be chosen so that new original-curve vertices may then be inserted one at a time, preserving its knot type and every earlier vertex. Consequently the same knot type occurs with exactly N vertices for every N ≥ 4d.

**Recorded verification:** Compiled and checked with Lean 4.36.0, with additional checks by Lean4Lean and Nanoda 0.4.17. The saved records report all three checks passed; Lean4Lean checked 54,570 declarations and Nanoda checked 56,758. The verification logs are included with the full project.

[Hand proof](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/raw/refs/heads/main/4d/Hand%20Proof.pdf) · [Lean proof](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/raw/refs/heads/main/4d/Lean%20Proof.lean)

The Lean file contains the main proof and imports supporting modules. To compile it, download the [full project](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/releases/download/proof-projects-v1/4d-lean-project.zip).
