import TrexagonCompat
import Trefoil.TorusDiagram
namespace Trefoil.Diagram.StandardMatch
open Real Set
noncomputable section

def radiusGap (u : ℝ) := √((1+(4*u^3-3*u))/2)

theorem radiusGap_continuous : Continuous radiusGap := by unfold radiusGap; fun_prop

theorem radiusGap_cos (t : ℝ) : radiusGap (cos (2*t))=|cos (3*t)| := by
  unfold radiusGap
  have triple := cos_three_mul (2*t)
  have dbl := cos_two_mul (3*t)
  have e : 3*(2*t)=2*(3*t) := by ring
  rw [e,dbl] at triple
  rw [show (1+(4*cos (2*t)^3-3*cos (2*t)))/2 = (cos (3*t))^2 by linarith only [triple]]
  exact sqrt_sq_eq_abs _

theorem torus_ordered_radii (t : ℝ) :
    min (radius t) (radius (t-π))=2-radiusGap (cos (2*t)) ∧
    max (radius t) (radius (t-π))=2+radiusGap (cos (2*t)) := by
  rw [radiusGap_cos]
  have e : 3*(t-π)=(3*t-π)-2*π := by ring
  simp only [radius,e,cos_sub_two_pi,cos_sub_pi]
  by_cases h : 0≤cos (3*t)
  · simp [abs_of_nonneg h,min_eq_right (by linarith : 2+ -cos (3*t) ≤ 2+cos (3*t)),
      max_eq_left (by linarith : 2+ -cos (3*t) ≤ 2+cos (3*t))]
    <;> ring
  · have k := le_of_lt (lt_of_not_ge h)
    simp [abs_of_nonpos k,min_eq_left (by linarith : 2+cos (3*t) ≤ 2+ -cos (3*t)),
      max_eq_right (by linarith : 2+cos (3*t) ≤ 2+ -cos (3*t))]
    <;> ring

theorem radiusGap_vanishes {u : ℝ} (hu : -1≤u) :
    radiusGap u=0 ↔ u= -1 ∨ u=1/2 := by
  have factor : (1+(4*u^3-3*u))/2 = ((u+1)*(2*u-1)^2)/2 := by ring
  have hn : 0≤ (u+1)*(2*u-1)^2/2 := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  rw [radiusGap,factor, sqrt_eq_zero hn]
  constructor
  · intro e
    have h : (u+1)*(2*u-1)^2=0 := by linarith
    rcases mul_eq_zero.mp h with h|h
    · left; linarith
    · right; have h' := (pow_eq_zero_iff (by norm_num : (2:ℕ)≠0)).mp h; linarith
  · rintro (rfl|rfl) <;> norm_num

def signedGap (u : ℝ) := (2*u-1)*√((1+u)/2)

theorem signedGap_cos {t : ℝ} (forward : 0 ≤ cos t) :
    signedGap (cos (2*t)) = cos (3*t) := by
  have sq : (1+cos (2*t))/2=(cos t)^2 := by rw [cos_two_mul]; ring
  rw [signedGap,sq,sqrt_sq_eq_abs,abs_of_nonneg forward,cos_three_mul,cos_two_mul]
  ring

end
end Trefoil.Diagram.StandardMatch
