import TrexagonCompat
import Trefoil.Ambient

namespace Trefoil.Nondevelopable
open Set Metric
noncomputable section

private def radialFactor (R c n : ℝ) := (R+c*(max R n-R))/max R n

private def radialPush (R c : ℝ) (w : ℂ) := radialFactor R c ‖w‖ • w

private theorem radialFactor_positive {R c : ℝ} (rp : 0<R) (cp : 0<c) (n : ℝ) : 0<radialFactor R c n :=
  div_pos (add_pos_of_pos_of_nonneg rp (mul_nonneg cp.le (sub_nonneg.mpr (le_max_left ..)))) (rp.trans_le (le_max_left ..))

private theorem radialPush_fixed {R : ℝ} (rp : 0<R) (c : ℝ) {w : ℂ} (h : ‖w‖≤R) :
    radialPush R c w=w := by simp [radialPush,radialFactor,max_eq_left h,rp.ne']

private theorem radialPush_norm {R c : ℝ} (rp : 0<R) (cp : 0<c) {w : ℂ} (h : R≤‖w‖) :
    ‖radialPush R c w‖=R+c*(‖w‖-R) := by
  rw [radialPush,norm_smul,Real.norm_of_nonneg (radialFactor_positive rp cp _).le,
    radialFactor,max_eq_right h,div_mul_cancel₀ _ (rp.trans_le h).ne']

private theorem radialPush_inverse {R c : ℝ} (rp : 0<R) (cp : 0<c) (w : ℂ) :
    radialPush R c⁻¹ (radialPush R c w)=w := by
  rcases le_total ‖w‖ R with low|high
  · rw [radialPush_fixed rp c low,radialPush_fixed rp c⁻¹ low]
  · have inside := radialPush_norm rp cp high
    have hp : 0<R+c*(‖w‖-R) := add_pos_of_pos_of_nonneg rp (mul_nonneg cp.le (sub_nonneg.mpr high))
    have large : R≤R+c*(‖w‖-R) := by linarith [mul_nonneg cp.le (sub_nonneg.mpr high)]
    change radialFactor R c⁻¹ ‖radialPush R c w‖ • (radialFactor R c ‖w‖ • w)=w
    rw [inside,smul_smul]
    suffices coef : radialFactor R c⁻¹ (R+c*(‖w‖-R))*radialFactor R c ‖w‖=1 by rw [coef,one_smul]
    simp only [radialFactor,max_eq_right large,max_eq_right high]
    field_simp [hp.ne',(rp.trans_le high).ne',cp.ne'] <;> ring

theorem compress_bounded_screen {R : ℝ} (rp : 0<R) (r1 : R<1) (bound : ℝ) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ w : ℂ, ‖w‖≤R → H w=w) ∧ ∀ w : ℂ, ‖w‖≤bound → ‖H w‖<1 := by
  let c := (1-R)/(2*(|bound|+1))
  have cp : 0<c := div_pos (sub_pos.mpr r1) (by positivity)
  have cont (d : ℝ) : Continuous (radialPush R d) := by
    unfold radialPush radialFactor
    fun_prop (disch := exact fun w => (rp.trans_le (le_max_left ..)).ne')
  let H : ℂ ≃ₜ ℂ := ⟨⟨radialPush R c,radialPush R c⁻¹,radialPush_inverse rp cp,
    fun w => by simpa using! radialPush_inverse rp (inv_pos.mpr cp) w⟩,cont c,cont c⁻¹⟩
  refine ⟨H,fun w h => radialPush_fixed rp c h,?_⟩
  intro w h
  change ‖radialPush R c w‖<1
  rcases le_total ‖w‖ R with low|high
  · rw [radialPush_fixed rp c low]; exact low.trans_lt r1
  · rw [radialPush_norm rp cp high]
    have iden : c*(2*(|bound|+1))=1-R := div_mul_cancel₀ _ (by positivity)
    have smaller : ‖w‖-R<2*(|bound|+1) := by linarith [le_abs_self bound,abs_nonneg bound]
    linarith [mul_lt_mul_of_pos_left smaller cp]

end
end Trefoil.Nondevelopable
