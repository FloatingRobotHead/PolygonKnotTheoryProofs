# Intrexagon theorem README

Every nontrivial regular real-analytic knot K: ℝ/ℤ → ℝ³ has six distinct points, in their cyclic order on K, whose consecutive straight segments form an embedded trefoil or its mirror.

**Recorded verification:** Compiled and checked with Lean 4.36.0. The saved build and recursive dependency and axiom audit passed, permitting only propext, Classical.choice, and Quot.sound. No separate independent kernel check is recorded for this release. The verification logs are included with the full project.

[Intrexagon Hand Proof](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/raw/refs/heads/main/intrexagon/Intrexagon%20Hand%20Proof.pdf) · [Intrexagon Lean Proof](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/raw/refs/heads/main/intrexagon/Intrexagon%20Lean%20Proof.lean)

The Lean file contains the main proof and imports supporting modules. To compile it, download the [full project](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/releases/download/proof-projects-v1/intrexagon-lean-project.zip).
