import ExteriorClosedCurves
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Independently align the two planar cores before applying the common disk
comparison. The planar isotopies are lifted without changing any heights. -/
theorem compare_after_motion {A : Type*} [Fintype A] {L : DescendingOutsideIntervals A}
    {p q : ℝ → ProjectionPlane} (hp : Continuous p) (hq : Continuous q) (z : ℝ → ℝ) (hz : Continuous z)
    (P Q : AmbientIsotopy ProjectionPlane) {r : ℝ} (hr : 0<r) {chart : ProjectionPlane ≃ₜ ProjectionPlane}
    (disk : DiskPeriod L r chart (P.homeomorph 1 ∘ p) (Q.homeomorph 1 ∘ q))
    (clock : ∀ t ∈ L.outside, z t = -t) :
    AmbientRelated
      (closedSource 1 0 (fun t => pullPoint (p t).1 (p t).2 (z t)))
      (closedSource 1 0 (fun t => pullPoint (q t).1 (q t).2 (z t))) := by
  have lift (F : AmbientIsotopy ProjectionPlane) (a : ℝ → ProjectionPlane) : AmbientRelated
      (closedSource 1 0 (fun t => pullPoint (a t).1 (a t).2 (z t)))
      (closedSource 1 0 (fun t => pullPoint ((F.homeomorph 1 ∘ a) t).1 ((F.homeomorph 1 ∘ a) t).2 (z t))) := by
    refine ⟨F.withHeight,fun x => ?_⟩
    let t := (AddCircle.equivIco (1:ℝ) 0 x).val
    change F.withHeight.homeomorph 1 (pullPoint (a t).1 (a t).2 (z t)) =
      pullPoint (F.homeomorph 1 (a t)).1 (F.homeomorph 1 (a t)).2 (z t)
    generalize a t = v; rcases v with ⟨x,y⟩; rfl
  exact ambientRelated_trans (lift P p) (ambientRelated_trans
    (compare_closed ((P.homeomorph 1).continuous.comp hp) ((Q.homeomorph 1).continuous.comp hq) z hz hr disk clock)
    (ambientRelated_symm (lift Q q)))

#print axioms compare_after_motion
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
