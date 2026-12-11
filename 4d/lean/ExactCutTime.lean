import SmoothDeletionDiagram
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section

def affineTime (R s : ℝ) := (smoothClock s-1/2)/longCutSlope R
private def plusW (R s : ℝ) := Real.smoothTransition (s-R)
private def minusW (R s : ℝ) := Real.smoothTransition (-s-R)
private def weight (R s : ℝ) := plusW R s + minusW R s
/-- The inverse change of parameter is affine in the circle clock on the whole
knot body. Its transition back to the identity occurs out on the straight ends. -/
def exactTime (R s : ℝ) := affineTime R s + weight R s * (s-affineTime R s)

theorem exactTime_core {R s : ℝ} (hs : |s| ≤ R) : exactTime R s = affineTime R s := by
  obtain ⟨a,b⟩ := abs_le.mp hs
  simp [exactTime,weight,plusW,minusW,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr b),
    Real.smoothTransition.zero_of_nonpos (show -s-R ≤ 0 by linarith)]

theorem exactTime_tail {R s : ℝ} (hR : 6 ≤ R) (hs : R+1 ≤ |s|) : exactTime R s = s := by
  rcases le_abs.mp hs with h|h
  · simp [exactTime,weight,plusW,minusW,Real.smoothTransition.one_of_one_le (show 1 ≤ s-R by linarith),
      Real.smoothTransition.zero_of_nonpos (show -s-R ≤ 0 by linarith)]
  · simp [exactTime,weight,plusW,minusW,Real.smoothTransition.one_of_one_le (show 1 ≤ -s-R by linarith),
      Real.smoothTransition.zero_of_nonpos (show s-R ≤ 0 by linarith)]

private theorem slope_mul {R : ℝ} (hR : 6 ≤ R) : longCutSlope R * R = 1/2-R⁻¹ := by
  unfold longCutSlope; field_simp

private theorem tail_gap {R s : ℝ} (hR : 6 ≤ R) (hs : R ≤ s) :
    (1/2-s⁻¹)/longCutSlope R ≤ s := by
  have r : 0 < R := by linarith
  have t : 0 < s := by linarith
  have m := longCutSlope_pos (show 2<R by linarith)
  have ri : R⁻¹ ≤ 1/6 := by rw [inv_eq_one_div]; exact (div_le_div_iff₀ r (by norm_num)).mpr (by linarith)
  have mr := slope_mul hR
  have step : R⁻¹ ≤ longCutSlope R * s := by linarith [mul_le_mul_of_nonneg_left hs m.le]
  have fac := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr step)
  have a : R * R⁻¹ = 1 := mul_inv_cancel₀ r.ne'
  have b : s * s⁻¹ = 1 := mul_inv_cancel₀ t.ne'
  apply (div_le_iff₀ m).mpr
  apply (mul_le_mul_iff_left₀ t).1
  nlinarith [congrArg (fun x : ℝ => x*s) mr]

theorem exactTime_smooth (R : ℝ) : ContDiff ℝ ∞ (exactTime R) := by
  unfold exactTime affineTime weight plusW minusW
  have h := smoothClock_smooth
  fun_prop

private theorem affineD (R s : ℝ) :
    HasDerivAt (affineTime R) (deriv smoothClock s / longCutSlope R) s :=
  (((smoothClock_smooth.differentiable (by simp) s).hasDerivAt).sub_const _).div_const _

theorem exactTime_speed {R : ℝ} (hR : 6 ≤ R) (s : ℝ) : 0 < deriv (exactTime R) s := by
  have m := longCutSlope_pos (show 2<R by linarith)
  have v := affineD R s
  have pv := div_pos (smoothClock_speed s) m
  have gen (w : ℝ → ℝ) (dw : HasDerivAt w (deriv w s) s)
      (lo : 0 ≤ w s) (hi : w s ≤ 1) (ok : 0 ≤ deriv w s * (s-affineTime R s))
      (eq : exactTime R =ᶠ[𝓝 s] (fun z => affineTime R z + w z * (z-affineTime R z))) :
      0 < deriv (exactTime R) s := by
    have d := v.add (dw.mul ((hasDerivAt_id s).sub v))
    rw [eq.deriv_eq]
    change 0 < deriv (affineTime R + w * (id - affineTime R)) s
    rw [d.deriv]
    simp only [id_eq,Pi.sub_apply]
    by_cases zero : w s = 0
    · rw [zero]; linarith
    · have pos : 0 < w s := lt_of_le_of_ne lo (Ne.symm zero)
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) pv.le]
  by_cases core : |s| < R
  · have eq : exactTime R =ᶠ[𝓝 s] affineTime R := by
      filter_upwards [continuous_abs.continuousAt (gt_mem_nhds core)] with z hz using exactTime_core hz.le
    rwa [eq.deriv_eq,v.deriv]
  rcases le_abs.mp (le_of_not_gt core) with h|h
  · have ws : ContDiff ℝ ∞ (plusW R) := by unfold plusW; fun_prop
    have mono : Monotone (plusW R) := fun _ _ e => Real.smoothTransition.monotone (sub_le_sub_right e R)
    apply gen (plusW R) ((ws.differentiable (by simp) s).hasDerivAt)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (mul_nonneg mono.deriv_nonneg ?_) ?_
    · unfold affineTime
      rw [smoothClock_right (by linarith)]
      apply sub_nonneg.mpr
      convert tail_gap hR h using 2; ring
    · filter_upwards [lt_mem_nhds (show 0 < s by linarith)] with z hz
      simp [exactTime,weight,minusW,Real.smoothTransition.zero_of_nonpos (show -z-R ≤ 0 by linarith)]
  · have ws : ContDiff ℝ ∞ (minusW R) := by unfold minusW; fun_prop
    have anti : Antitone (minusW R) := fun _ _ e => Real.smoothTransition.monotone (by linarith)
    apply gen (minusW R) ((ws.differentiable (by simp) s).hasDerivAt)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (mul_nonneg_of_nonpos_of_nonpos anti.deriv_nonpos ?_) ?_
    · unfold affineTime
      rw [smoothClock_left (by linarith)]
      have gap := tail_gap hR (s := -s) (by linarith)
      rw [inv_neg] at gap
      apply sub_nonpos.mpr
      calc s ≤ -((1/2- -s⁻¹)/longCutSlope R) := by linarith
           _ = _ := by ring
    · filter_upwards [gt_mem_nhds (show s < 0 by linarith)] with z hz
      simp [exactTime,weight,plusW,Real.smoothTransition.zero_of_nonpos (show z-R ≤ 0 by linarith)]

end
end KnotRemanence.PolygonRounding
