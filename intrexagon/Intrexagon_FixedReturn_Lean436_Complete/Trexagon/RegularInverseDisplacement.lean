import TrexagonCompat
import RegularFanCoordinates

namespace Trefoil
open Set
open scoped NNReal

theorem inverse_displacement_lipschitz (F : Space ≃ₜ Space) {U : Set Space} {c : ℝ≥0}
    (small : c < 1) (lip : LipschitzOnWith c (fun x => F x-x) U) :
    LipschitzOnWith (c/(1-c)) (fun x => F.symm x-x) (F '' U) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
  rw [F.symm_apply_apply,F.symm_apply_apply]
  have h : ‖(F u-u)-(F v-v)‖ ≤ (c:ℝ)*‖u-v‖ := by
    simpa only [dist_eq_norm] using! lip.dist_le_mul u hu v hv
  have diff : (u-v)-(F u-F v) = -((F u-u)-(F v-v)) := by abel
  have loss := norm_sub_norm_le (u-v) (F u-F v)
  rw [diff,norm_neg] at loss
  have dp : 0 < 1-(c:ℝ) := sub_pos.mpr small
  have lower : (1-(c:ℝ))*‖u-v‖ ≤ ‖F u-F v‖ := by nlinarith
  have invBound : ‖u-v‖ ≤ ‖F u-F v‖/(1-(c:ℝ)) := (le_div_iff₀ dp).mpr (by nlinarith)
  have inverseDiff : (u-F u)-(v-F v) = -((F u-u)-(F v-v)) := by abel
  rw [dist_eq_norm,inverseDiff,norm_neg,dist_eq_norm,NNReal.coe_div,
    NNReal.coe_sub small.le,NNReal.coe_one]
  calc
    _ ≤ (c:ℝ)*‖u-v‖ := h
    _ ≤ (c:ℝ)*(‖F u-F v‖/(1-(c:ℝ))) := mul_le_mul_of_nonneg_left invBound c.coe_nonneg
    _ = _ := by ring

end Trefoil
