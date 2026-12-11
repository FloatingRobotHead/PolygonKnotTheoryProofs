import TrexagonCompat
import MovingFocus

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

theorem connector_clearance {z : ℝ → ℝ} {b C c : ℝ} (hb : 0 < b)
    (hC : 0 ≤ C) (hc : 0 < c)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ U δ : ℝ, |U| ≤ C*s^4 → 0 ≤ δ →
      StrictMono (fun k : ℝ => s*((1-k)*U + k*(z s+δ*s))) ∧
      ∀ k ∈ Icc c 1, 0 < s*((1-k)*U + k*(z s+δ*s)) := by
  filter_upwards [regularized_height_sign z hb (C := 1) zero_le_one hC jet,
    regularized_height_sign z hb (C := 1) zero_le_one (div_nonneg hC hc.le) jet] with s h h'
  intro U δ hU hδ
  have Y : |s^2| ≤ 1*s^2 := by rw [abs_of_nonneg (sq_nonneg _),one_mul]
  have power : (s^2)^2 = s^4 := by ring
  have slope := h (s^2) U δ Y (by simpa [power] using! hU) hδ
  refine ⟨?_,?_⟩
  · intro a d ad
    apply sub_pos.mp
    convert! mul_pos (sub_pos.mpr ad) slope using 1 <;> dsimp <;> ring
  · intro k hk
    have kp : 0 < k := hc.trans_le hk.1
    have kk : 1-k ≤ 1 := by linarith
    have fac : (1-k)/k ≤ 1/c := by
      apply div_le_div_of_nonneg_right kk kp.le |>.trans
      exact one_div_le_one_div_of_le hc hk.1
    have small : |-(1-k)/k*U| ≤ (C/c)*(s^2)^2 := by
      rw [abs_mul,abs_div,abs_neg,abs_of_nonneg (sub_nonneg.mpr hk.2),abs_of_pos kp,power]
      calc (1-k)/k*|U| ≤ (1/c)*(C*s^4) :=
              mul_le_mul fac hU (abs_nonneg _) (one_div_nonneg.mpr hc.le)
           _ = _ := by ring
    have signed := h' (s^2) (-(1-k)/k*U) δ Y small hδ
    have identity : s*((1-k)*U+k*(z s+δ*s)) = k*(s*(z s+δ*s-(-(1-k)/k*U))) := by
      field_simp [kp.ne'] <;> ring <;> simp
    rw [identity]
    exact mul_pos kp signed
end Trefoil.MovingFocus
