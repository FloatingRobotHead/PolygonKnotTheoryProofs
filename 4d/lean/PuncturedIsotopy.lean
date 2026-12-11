import ClosureComparison
namespace KnotRemanence.Oriented.Progress.ClosureComparison
open Topology OnePoint
noncomputable section

variable {X : Type*} [TopologicalSpace X]

private def finiteMap (h : OnePoint X ≃ₜ OnePoint X) (p : h ∞ = ∞) (x : X) : X :=
  (OnePoint.ne_infty_iff_exists.mp (show h (x : OnePoint X) ≠ ∞ from
    fun eq => OnePoint.coe_ne_infty x (h.injective (eq.trans p.symm)))).choose

private theorem coe_finiteMap (h : OnePoint X ≃ₜ OnePoint X) (p : h ∞ = ∞) (x : X) :
    ((finiteMap h p x : X) : OnePoint X) = h (x : OnePoint X) :=
  (OnePoint.ne_infty_iff_exists.mp (show h (x : OnePoint X) ≠ ∞ from
    fun eq => OnePoint.coe_ne_infty x (h.injective (eq.trans p.symm)))).choose_spec

private theorem back_pole (h : OnePoint X ≃ₜ OnePoint X) (p : h ∞ = ∞) : h.symm ∞ = ∞ := by
  exact (congrArg h.symm p).symm.trans (h.symm_apply_apply ∞)

private def finiteHomeomorph (h : OnePoint X ≃ₜ OnePoint X) (p : h ∞ = ∞) : X ≃ₜ X where
  toFun := finiteMap h p
  invFun := finiteMap h.symm (back_pole h p)
  left_inv x := OnePoint.coe_injective (by rw [coe_finiteMap, coe_finiteMap, h.symm_apply_apply])
  right_inv x := OnePoint.coe_injective (by rw [coe_finiteMap, coe_finiteMap, h.apply_symm_apply])
  continuous_toFun := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by
    simpa only [Function.comp_def, coe_finiteMap] using h.continuous.comp OnePoint.continuous_coe)
  continuous_invFun := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by
    simpa only [Function.comp_def, coe_finiteMap] using h.symm.continuous.comp OnePoint.continuous_coe)

/-- An ambient isotopy fixing the deleted point throughout restricts to the open chart. -/
def restrictFinite (H : AmbientIsotopy (OnePoint X)) (p : ∀ t, H.homeomorph t ∞ = ∞) :
    AmbientIsotopy X where
  homeomorph t := finiteHomeomorph (H.homeomorph t) (p t)
  continuous := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by
    change Continuous (fun z : unitInterval × X => ((finiteMap (H.homeomorph z.1) (p z.1) z.2 : X) : OnePoint X))
    simp only [coe_finiteMap]
    exact H.continuous.comp (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)))
  continuous_symm := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (by
    change Continuous (fun z : unitInterval × X => ((finiteMap (H.homeomorph z.1).symm (back_pole _ (p z.1)) z.2 : X) : OnePoint X))
    simp only [coe_finiteMap]
    exact H.continuous_symm.comp (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)))
  start := by
    ext x
    apply OnePoint.coe_injective
    change ((finiteMap (H.homeomorph 0) (p 0) x : X) : OnePoint X) = (x : OnePoint X)
    rw [coe_finiteMap,H.start]
    rfl

@[simp] theorem coe_restrictFinite (H : AmbientIsotopy (OnePoint X))
    (p : ∀ t, H.homeomorph t ∞ = ∞) (t : unitInterval) (x : X) :
    ((restrictFinite H p).homeomorph t x : OnePoint X) = H.homeomorph t (x : OnePoint X) :=
  coe_finiteMap (H.homeomorph t) (p t) x

#print axioms restrictFinite
end
end KnotRemanence.Oriented.Progress.ClosureComparison
