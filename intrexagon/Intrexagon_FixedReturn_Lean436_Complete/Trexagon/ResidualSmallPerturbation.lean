import TrexagonCompat
import NondevelopableBoundaryCollarMetric

namespace Trefoil.Nondevelopable
open Set
open scoped NNReal
noncomputable section

theorem residual_constant_threshold (L : ℝ≥0) {δ : ℝ} (dp : 0<δ) :
    ∃ c : ℝ≥0, 0<c ∧ c<1 ∧ ∃ b : ℝ≥0, 0<b ∧
      (c*(1-c)⁻¹)*(L+b)+b≤Real.toNNReal δ := by
  let c : ℝ≥0 := ⟨min (1/4:ℝ) (δ/(4*((L:ℝ)+1))),
    le_min (by norm_num) (by positivity)⟩
  let b : ℝ≥0 := ⟨min 1 (δ/2),le_min zero_le_one (half_pos dp).le⟩
  have cp : 0<c := by
    change (0:ℝ)<min (1/4) (δ/(4*((L:ℝ)+1)))
    exact lt_min (by norm_num) (by positivity)
  have cq : (c:ℝ)≤1/4 := min_le_left ..
  have cm : (c:ℝ)≤δ/(4*((L:ℝ)+1)) := min_le_right ..
  have cs : c<1 := by change (c:ℝ)<1; linarith
  have bp : 0<b := by
    change (0:ℝ)<min 1 (δ/2)
    exact lt_min zero_lt_one (half_pos dp)
  have bone : (b:ℝ)≤1 := min_le_left ..
  have bd : (b:ℝ)≤δ/2 := min_le_right ..
  have den : 0<1-(c:ℝ) := by linarith
  have inverse : (1-(c:ℝ))⁻¹≤2 := by
    rw [inv_eq_one_div,div_le_iff₀ den]
    linarith
  have cproduct : (c:ℝ)*((L:ℝ)+1)≤δ/4 := by
    have bound := (le_div_iff₀ (show 0<4*((L:ℝ)+1) by positivity)).mp cm
    nlinarith
  have ratio : (c:ℝ)*(1-(c:ℝ))⁻¹≤2*(c:ℝ) := by
    simpa only [mul_comm] using! mul_le_mul_of_nonneg_left inverse c.property
  have bound : (c:ℝ)*(1-(c:ℝ))⁻¹*((L:ℝ)+(b:ℝ))+(b:ℝ)≤δ := by
    calc
      _ ≤ (2*(c:ℝ))*((L:ℝ)+1)+(b:ℝ) := add_le_add_left
        (mul_le_mul ratio (add_le_add_right bone _) (by positivity) (by positivity)) _
      _ ≤ δ := by nlinarith
  refine ⟨c,cp,cs,b,bp,?_⟩
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_sub cs.le,
    NNReal.coe_one,Real.coe_toNNReal δ dp.le] using bound

theorem residual_small_perturbation
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    (L : ℝ≥0) {δ : ℝ} (dp : 0<δ) :
    ∃ c : ℝ≥0, 0<c ∧ c<1 ∧ ∃ b : ℝ≥0, 0<b ∧
      ∀ (H : E ≃ₜ E),
        LipschitzWith c (fun x => H x-x) →
        (∀ x, ‖H x-x‖≤δ/2) → ∀ (f g : X → E),
        LipschitzWith L f → LipschitzWith b (fun x => g x-f x) →
        (∀ x, ‖g x-f x‖≤δ/2) →
        (∀ x, ‖H.symm (g x)-f x‖≤δ) ∧
          LipschitzWith (Real.toNNReal δ) (fun x => H.symm (g x)-f x) := by
  obtain ⟨c,cp,cs,b,bp,constant⟩ := residual_constant_threshold L dp
  refine ⟨c,cp,cs,b,bp,?_⟩
  intro H lip uniform f g base variation values
  obtain ⟨bound,regular⟩ := residual_edge_displacement_bounds H cs lip uniform
    f g base variation values
  exact ⟨fun x => by simpa only [add_halves] using! bound x,regular.weaken constant⟩

end
end Trefoil.Nondevelopable
