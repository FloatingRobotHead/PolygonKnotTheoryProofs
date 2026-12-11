import TrexagonCompat
import RegularFiniteIsolation

namespace Trefoil.Cone.LateralGraphBox
open Set Metric
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {i : ℝ}

theorem inner_cylinder_subset (B : LateralGraphBox K i) {ρ L R : ℝ}
    (low : B.L≤L) (high : R≤B.R) :
    {v : Space | B.observation v∈Icc L R ∧
      ‖(⟨v 1,v 2⟩ : ℂ)‖≤ρ}⊆B.closedCylinder ρ := by
  intro v hv
  refine ⟨⟨?_,?_⟩,hv.2⟩
  · change 0≤(B.observation v-B.L)/(B.R-B.L)
    exact div_nonneg (sub_nonneg.mpr (low.trans hv.1.1)) (sub_nonneg.mpr B.gap.le)
  · change (B.observation v-B.L)/(B.R-B.L)≤1
    apply (div_le_one (sub_pos.mpr B.gap)).mpr
    linarith [hv.1.2]

theorem source_clearance_inner (B : LateralGraphBox K i) {a b ρ α β : ℝ}
    (hp : 0<ρ)
    (clear : ∀ s∈Icc a b, s∉Ioo B.l B.r →
      K.curve s∈RegularResolution.cylinderExterior (B.scaledChart ρ hp).symm)
    (ha : α∈Icc B.l B.r) (hb : β∈Icc B.l B.r) :
    ∀ s∈Icc a b, s∉Ioo α β →
      B.observation (K.curve s)≤B.front α ∨
      B.front β≤B.observation (K.curve s) ∨
      ρ≤‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ := by
  intro s hs off
  have left := B.front_strictMono.monotoneOn (left_mem_Icc.mpr (B.before.trans B.after).le) ha ha.1
  have right := B.front_strictMono.monotoneOn hb (right_mem_Icc.mpr (B.before.trans B.after).le) hb.2
  rw [B.front_left] at left
  rw [B.front_right] at right
  by_cases within : s∈Ioo B.l B.r
  · rcases not_and_or.mp off with lower|upper
    · exact Or.inl (B.front_strictMono.monotoneOn (Ioo_subset_Icc_self within) ha
        (le_of_not_gt lower))
    · exact Or.inr (Or.inl (B.front_strictMono.monotoneOn hb (Ioo_subset_Icc_self within)
        (le_of_not_gt upper)))
  · have exterior := (B.scaled_cylinder_exterior hp _).mp (clear s hs within)
    rcases exterior with below|above|normal
    · left
      change (B.observation (K.curve s)-B.L)/(B.R-B.L)≤0 at below
      have multiplied := mul_nonpos_of_nonpos_of_nonneg below (sub_nonneg.mpr B.gap.le)
      rw [div_mul_cancel₀ _ (sub_pos.mpr B.gap).ne'] at multiplied
      linarith
    · right; left
      change 1≤(B.observation (K.curve s)-B.L)/(B.R-B.L) at above
      have multiplied := (le_div_iff₀ (sub_pos.mpr B.gap)).mp above
      linarith
    · exact Or.inr (Or.inr normal)

end
end Trefoil.Cone.LateralGraphBox
