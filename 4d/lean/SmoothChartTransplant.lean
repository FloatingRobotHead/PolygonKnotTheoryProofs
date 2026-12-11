import SmoothSmallDisplacement
import CompactChartMotion
namespace KnotRemanence.MarkedPlane
open Set Filter Topology CompactChartMotion
open scoped ContDiff
noncomputable section

/-- Transplanting a smooth compactly supported motion through a smooth local
chart preserves smoothness of its endpoint and inverse everywhere in the plane. -/
theorem smooth_transplant (C : OpenPartialHomeomorph ProjectionPlane ProjectionPlane)
    (H : AmbientIsotopy ProjectionPlane) (K : Set ProjectionPlane) (kc : IsCompact K)
    (ki : K ⊆ C.source) (sup : Supported H K) (hs : SmoothEnd H)
    (c : ∀ x ∈ C.source, ContDiffAt ℝ ∞ (C : ProjectionPlane → ProjectionPlane) x)
    (d : ∀ x ∈ C.target, ContDiffAt ℝ ∞ (C.symm : ProjectionPlane → ProjectionPlane) x) :
    SmoothEnd (transplant C H K kc ki sup) := by
  have one (M : AmbientIsotopy ProjectionPlane) (ss : Supported M K)
      (sm : ContDiff ℝ ∞ (M.homeomorph 1 : ProjectionPlane → ProjectionPlane)) :
      ContDiff ℝ ∞ ((transplant C M K kc ki ss).homeomorph 1 : ProjectionPlane → ProjectionPlane) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases yt : y ∈ C.target
    · have src : M.homeomorph 1 (C.symm y) ∈ C.source := by
        by_contra n
        have fixed := ss 1 (M.homeomorph 1 (C.symm y)) (fun h => n (ki h))
        have e := (M.homeomorph 1).injective fixed
        rw [e] at n
        exact n (C.map_target yt)
      have alg := (c _ src).comp y (sm.contDiffAt.comp y (d _ yt))
      apply alg.congr_of_eventuallyEq
      filter_upwards [C.open_target.mem_nhds yt] with z hz
      have e := transplant_on C M K kc ki ss 1 (C.map_target hz)
      rw [C.right_inv hz] at e
      exact e
    · have image_closed := (kc.image_of_continuousOn (C.continuousOn.mono ki)).isClosed
      have outside : y ∉ C '' K := fun ⟨x,h,e⟩ => yt (e ▸ C.map_source (ki h))
      apply (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := y)).congr_of_eventuallyEq
      filter_upwards [image_closed.isOpen_compl.mem_nhds outside] with z hz
      exact transplant_off C M K kc ki ss 1 hz
  exact ⟨one H sup hs.1,one H.symm (symm_supported H K sup) hs.2⟩

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.smooth_transplant
