# Continuous Hopf link theorem README

Every nonsplit pair of continuous simple closed curves in ℝ³ contains two inscribed triangles forming a Hopf link, one on each curve.

The two curves are disjoint. Nonsplitting means that no embedded sphere disjoint from both separates them. An inscribed triangle joins three distinct points of its curve by straight segments. The conclusion uses one ambient isotopy of ℝ³ carrying the union of the two triangle boundaries to the union of the circles {(cos t, sin t, 0): t ∈ ℝ} and {(1 + cos t, 0, sin t): t ∈ ℝ}.

**Recorded verification:** Compiled and checked with Lean 4.36.0. The saved build and recursive dependency and axiom audit passed for all 244 public theorem roots, including the final existence theorems, permitting only propext, Classical.choice, and Quot.sound. No separate independent kernel check is recorded for this release. The verification logs are included with the full project.

[Hopf Link Hand Proof](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/raw/refs/heads/main/hopf/Hopf%20Link%20Hand%20Proof.txt) · [Hopf Link Lean Proof](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/raw/refs/heads/main/hopf/Hopf%20Link%20Lean%20Proof.lean)

The Lean file contains the main proof and imports supporting modules. To compile it, download the [full project](https://github.com/FloatingRobotHead/PolygonKnotTheoryProofs/releases/download/proof-projects-v1/hopf-lean-project.zip).
