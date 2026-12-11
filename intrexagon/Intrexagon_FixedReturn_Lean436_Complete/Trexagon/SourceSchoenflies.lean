import TrexagonCompat
import PLBandTheorem

namespace TrexagonTransfer.SourceText
open Set Metric Topology Trefoil Trefoil.Tangle PlanarBand.Direct
noncomputable section
open private equatorialModel from PLBandTheorem

noncomputable def unitSphereEquator : sphere (0 : Space) 1 ≃ₜ equator := by
  let T := (LinearEquiv.smulOfNeZero ℝ Space 2 (by norm_num)).toContinuousLinearEquiv.toHomeomorph
  have scaled : T '' sphere (0 : Space) 1 = ModelSphere := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (2 : ℝ) • x ∈ sphere (0 : Space) 2
      simp [mem_sphere_zero_iff_norm,norm_smul, mem_sphere_zero_iff_norm.mp hx]
    · intro hy
      have hy' : ‖y‖ = 2 := mem_sphere_zero_iff_norm.mp hy
      refine ⟨(1/2 : ℝ) • y,?_,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),hy']
        norm_num
      · change (2 : ℝ) • ((1/2 : ℝ) • y) = y
        rw [smul_smul]; norm_num
  exact ((T.image _).trans (Homeomorph.setCongr scaled)).trans equatorialModel

noncomputable def GeneralisedSchoenflies : Prop :=
  ∀ K : Set AmbientThreeSphere, Nonempty (sphere (0 : Space) 1 ≃ₜ K) →
    LocallyFlatSurface K → ∃ H : AmbientThreeSphere ≃ₜ AmbientThreeSphere, H '' equator = K

theorem schoenflies_equator_iff : GeneralisedSchoenflies ↔ Schoenflies := by
  constructor
  · rintro source K ⟨h⟩
    exact source K ⟨unitSphereEquator.trans h⟩
  · rintro source K ⟨h⟩
    exact source K ⟨unitSphereEquator.symm.trans h⟩

end
end TrexagonTransfer.SourceText
