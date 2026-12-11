import TrexagonCompat
import RegularShortcutAssembly
import RegularInnerIsolation

namespace Trefoil.Cone.LateralGraphBox
open Set
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {i : ℝ}

noncomputable def innerScaledChart (B : LateralGraphBox K i) (L R ρ : ℝ) (gap : L<R) (hp : 0<ρ) :
    Space ≃ₜ ℝ × ℂ :=
  (sourceSlabChart B.shear L R gap).trans (normalRescale ρ hp)

theorem inner_scaled_closed_subset (B : LateralGraphBox K i) {L R ρ : ℝ}
    (gap : L<R) (hp : 0<ρ) (low : B.L≤L) (high : R≤B.R) :
    RegularResolution.closedCylinder (B.innerScaledChart L R ρ gap hp).symm⊆B.closedCylinder ρ := by
  intro v hv
  apply B.inner_cylinder_subset low high
  have first := hv.1.1
  have last := hv.1.2
  have normal := hv.2
  change 0≤(B.observation v-L)/(R-L) at first
  change (B.observation v-L)/(R-L)≤1 at last
  have f := mul_nonneg first (sub_nonneg.mpr gap.le)
  rw [div_mul_cancel₀ _ (sub_pos.mpr gap).ne'] at f
  have l := (div_le_one (sub_pos.mpr gap)).mp last
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  change ‖ρ⁻¹ • (⟨v 1,v 2⟩ : ℂ)‖≤1 at normal
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at normal
  exact (div_le_one hp).mp normal

theorem inner_scaled_exterior (B : LateralGraphBox K i) {L R ρ : ℝ}
    (gap : L<R) (hp : 0<ρ) (v : Space) :
    v∈RegularResolution.cylinderExterior (B.innerScaledChart L R ρ gap hp).symm ↔
      B.observation v≤L ∨ R≤B.observation v ∨ ρ≤‖(⟨v 1,v 2⟩ : ℂ)‖ := by
  change (B.observation v-L)/(R-L)≤0 ∨ 1≤(B.observation v-L)/(R-L) ∨
    1≤‖ρ⁻¹ • (⟨v 1,v 2⟩ : ℂ)‖ ↔ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div]
  have lo : (B.observation v-L)/(R-L)≤0 ↔ B.observation v≤L := by
    constructor
    · intro h
      have multiplied := mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr gap.le)
      rw [div_mul_cancel₀ _ (sub_pos.mpr gap).ne'] at multiplied
      exact sub_nonpos.mp multiplied
    · intro h
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr gap.le)
  have hi : 1≤(B.observation v-L)/(R-L) ↔ R≤B.observation v := by
    rw [le_div_iff₀ (sub_pos.mpr gap)]
    constructor <;> intro h <;> linarith
  have norm : 1≤‖(⟨v 1,v 2⟩ : ℂ)‖/ρ ↔ ρ≤‖(⟨v 1,v 2⟩ : ℂ)‖ := by
    rw [le_div_iff₀ hp,one_mul]
  rw [lo,hi,norm]

theorem inner_scaled_source_clearance (B : LateralGraphBox K i) {a b ρ α β : ℝ}
    (hp : 0<ρ) (ha : α∈Icc B.l B.r) (hb : β∈Icc B.l B.r) (ab : α<β)
    (clear : ∀ s∈Icc a b, s∉Ioo B.l B.r →
      K.curve s∈RegularResolution.cylinderExterior (B.scaledChart ρ hp).symm) :
    ∀ s∈Icc a b, s∉Ioo α β → K.curve s∈RegularResolution.cylinderExterior
      (B.innerScaledChart (B.front α) (B.front β) ρ (B.front_strictMono ha hb ab) hp).symm := by
  intro s hs off
  exact (B.inner_scaled_exterior _ hp _).mpr (B.source_clearance_inner hp clear ha hb s hs off)

theorem inner_scaled_return_clearance (B : LateralGraphBox K i) {a l L R ρ f : ℝ}
    (anchor : K.curve a=0) (front : 0<B.front l) (gap : L<R) (hp : 0<ρ)
    (off : f∉Ioo (L/B.front l) (R/B.front l)) :
    edge (K.curve a) (K.curve l) f∈RegularResolution.cylinderExterior
      (B.innerScaledChart L R ρ gap hp).symm := by
  apply (B.inner_scaled_exterior gap hp _).mpr
  have value : B.observation (edge (K.curve a) (K.curve l) f)=f*B.front l := by
    simp [edge,anchor,LateralGraphBox.observation,LateralGraphBox.front]
  rw [value]
  rcases not_and_or.mp off with lo|hi
  · exact Or.inl ((le_div_iff₀ front).mp (le_of_not_gt lo))
  · exact Or.inr (Or.inl ((div_le_iff₀ front).mp (le_of_not_gt hi)))

end
end Trefoil.Cone.LateralGraphBox
