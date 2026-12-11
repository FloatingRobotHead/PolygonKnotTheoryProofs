import TrexagonCompat
import Trefoil.RailBandSeparator
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

private noncomputable def normMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) (x : X) : Y :=
  (‖x‖/‖e x‖) • e x

private theorem norm_normMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) (x : X) : ‖normMap e x‖=‖x‖ := by
  by_cases z : x=0
  · simp [z,normMap]
  have nz : ‖e x‖≠0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff e e.injective).mpr z)
  rw [normMap,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ nz]

private theorem normMap_inv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) (x : X) :
    normMap e.symm (normMap e x)=x := by
  by_cases z : x=0
  · simp [z,normMap]
  have nz : ‖e x‖≠0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff e e.injective).mpr z)
  have xp := norm_pos_iff.mpr z
  have pull : e.symm (normMap e x)=(‖x‖/‖e x‖) • x := by simp [normMap]
  rw [normMap,norm_normMap,pull,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul]
  convert! one_smul ℝ x using 2
  field_simp <;> ring
private theorem normMap_cont {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) : Continuous (normMap e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases eq : x=0
  · subst x
    rw [ContinuousAt,show normMap e 0=0 by simp [normMap],tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_normMap,norm_zero] using! (continuous_norm.tendsto (0:X))
  · exact (continuousAt_id.norm.div (e.continuous.continuousAt.norm)
      (norm_ne_zero_iff.mpr ((map_ne_zero_iff e e.injective).mpr eq))).smul e.continuous.continuousAt

theorem disk_cylinder_chart {h b : ℝ} (hp : 0<h) (bp : 0<b) :
    ∃ W : (ℝ × ℂ) ≃ₜ Space, ∀ x, ‖W x‖=max (|x.1|/h) (‖x.2‖/b) := by
  let E : (ℝ × ℂ) ≃L[ℝ] Space := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Space,Module.finrank_prod,Complex.finrank_real_complex])
  let R : (ℝ × ℂ) ≃ₜ Space :=
    { toFun := normMap E
      invFun := normMap E.symm
      left_inv := normMap_inv E
      right_inv := normMap_inv E.symm
      continuous_toFun := normMap_cont E
      continuous_invFun := normMap_cont E.symm }
  let T : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
    { toFun := fun x => (x.1/h,b⁻¹ • x.2)
      invFun := fun x => (x.1*h,b • x.2)
      left_inv := fun x => by simp [hp.ne',bp.ne',smul_smul]
      right_inv := fun x => by simp [hp.ne',bp.ne',smul_smul]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨T.trans R,fun x => ?_⟩
  change ‖normMap E (T x)‖=_
  rw [norm_normMap]
  change max ‖x.1/h‖ ‖b⁻¹ • x.2‖=_
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,norm_smul,Real.norm_of_nonneg (inv_pos.mpr bp).le,
    div_eq_inv_mul,div_eq_inv_mul (‖x.2‖)]

end
end Trefoil.Tangle
