import TerminalForestAssembly
import FinalActualTrees

namespace KnotRemanence.Oriented
open Set
noncomputable section

/-- A single set of weights valid for every deletion, with the high-degree weights zero. -/
theorem finiteType_to_oriented_polygon_weights_with_cutoff {G : Type*} [AddCommGroup G]
    {d : ℕ} (v : Curve → G) (hv : Invariant v) (ft : HasOrder (system d) v) :
    ∃ w : ArrowShape → G, (∀ k, d < arrowShapeSize k → w k = 0) ∧
      BoundedPolygonGaussFormula d (extended (fun J => v J-v unknot)) w :=
  PullValue.actual_polygon_weights v hv ft PullValue.proved_resolution_pulls
    (PullValue.terminal_matches_of_aligned_forests KnotRemanence.Oriented.PullValue.proved_terminal_tree_matches)

/-- Common oriented polygon weights for every regular deletion diagram. -/
theorem finiteType_to_oriented_polygon_weights {G : Type*} [AddCommGroup G]
    {d : ℕ} (hd : 1 ≤ d) (v : Curve → G) (hv : Invariant v)
    (ft : HasOrder (system d) v) :
    ∃ weight : ArrowShape → G,
      BoundedPolygonGaussFormula d (extended (fun J => v J - v unknot)) weight := by
  obtain ⟨w,_,h⟩ := finiteType_to_oriented_polygon_weights_with_cutoff v hv ft
  exact ⟨w,h⟩

/-- The manuscript's oriented 4d theorem for a period-one parametrization of the
source circle. The witness and all of its successive insertions lie on this same source. -/
theorem finite_type_knot_remanence {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : 1 ≤ d) (v : Curve → G) (hv : Invariant v) (ft : HasOrder (system d) v)
    (γ : ℝ → Point3) (periodic : Function.Periodic γ 1) (embedded : InjOn γ (Ico 0 1))
    (analytic : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (regular : ∀ t, sourceVelocity γ t ≠ 0)
    (detected : v (closedSource 1 0 γ) ≠ v unknot) :
    DetectionWithPadding d v γ :=
  manuscript_of_inputs d v (fun degree inv order =>
    finiteType_to_oriented_polygon_weights degree v inv order) Flat.planar_unknot
    hd hv ft γ periodic embedded analytic regular detected

#print axioms Flat.planar_unknot
#print axioms manuscript_of_inputs
#print axioms finiteType_to_oriented_polygon_weights
#print axioms finite_type_knot_remanence
end
end KnotRemanence.Oriented
