module

public import KnotRemanence.AnalyticFiberDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

/-- Two sequential scalar constraints have a triangular, invertible augmented
derivative when each constraint is regular in its own last variable. -/
def chainedAugmentEquiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : (Y × ℝ) →L[ℝ] ℝ) (E : ((Y × ℝ) × ℝ) →L[ℝ] ℝ)
    (hd : D (0, 1) ≠ 0) (he : E (0, 1) ≠ 0) :
    ((Y × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × Y) where
  toFun p := ((D p.1, E p), p.1.1)
  invFun q :=
    let s := (q.1.1 - D (q.2, 0)) / D (0, 1)
    ((q.2, s), (q.1.2 - E ((q.2, s), 0)) / E (0, 1))
  left_inv p := by
    rcases p with ⟨⟨y, s⟩, t⟩
    have hs : (D (y, s) - D (y, 0)) / D (0, 1) = s := by
      rw [linear_scalar_product_split D y s]
      field_simp [hd]
      ring
    dsimp
    rw [hs]
    apply Prod.ext
    · rfl
    · change (E ((y, s), t) - E ((y, s), 0)) / E (0, 1) = t
      rw [linear_scalar_product_split E (y, s) t]
      field_simp [he]
      ring
  right_inv q := by
    rcases q with ⟨⟨a, b⟩, y⟩
    apply Prod.ext
    · apply Prod.ext
      · change D (y, (a - D (y, 0)) / D (0, 1)) = a
        rw [linear_scalar_product_split]
        field_simp [hd]
        ring
      · change E ((y, (a - D (y, 0)) / D (0, 1)),
          (b - E ((y, (a - D (y, 0)) / D (0, 1)), 0)) / E (0, 1)) = b
        rw [linear_scalar_product_split]
        field_simp [he]
        ring
    · rfl
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  continuous_toFun := ((D.continuous.comp continuous_fst).prodMk E.continuous).prodMk
    continuous_fst.fst
  continuous_invFun := by fun_prop

theorem chainedAugmentEquiv_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : (Y × ℝ) →L[ℝ] ℝ) (E : ((Y × ℝ) × ℝ) →L[ℝ] ℝ)
    (hd : D (0, 1) ≠ 0) (he : E (0, 1) ≠ 0) (p : (Y × ℝ) × ℝ) :
    chainedAugmentEquiv D E hd he p = ((D p.1, E p), p.1.1) := rfl

theorem regular_chained_zeros_dimH_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [SecondCountableTopology Y]
    (F : (Y × ℝ) → ℝ) (G : ((Y × ℝ) × ℝ) → ℝ)
    (S : Set ((Y × ℝ) × ℝ))
    (hz : ∀ p ∈ S, F p.1 = 0 ∧ G p = 0)
    (ha : ∀ p ∈ S, AnalyticAt ℝ F p.1 ∧ AnalyticAt ℝ G p)
    (hv : ∀ p ∈ S, fderiv ℝ F p.1 (0, 1) ≠ 0 ∧ fderiv ℝ G p (0, 1) ≠ 0) :
    dimH S ≤ Module.finrank ℝ Y := by
  apply regular_level_dimH_le S (fun p => ((F p.1, G p), p.1.1))
  · intro p hp
    exact Prod.ext (hz p hp).1 (hz p hp).2
  · intro p hp
    refine ⟨chainedAugmentEquiv (fderiv ℝ F p.1) (fderiv ℝ G p)
      (hv p hp).1 (hv p hp).2, ?_⟩
    exact (((ha p hp).1.hasStrictFDerivAt.comp p hasStrictFDerivAt_fst).prodMk
      (ha p hp).2.hasStrictFDerivAt).prodMk
      (hasStrictFDerivAt_fst.comp p hasStrictFDerivAt_fst)

/-- Dependent successive analytic fibers, not only independent companions,
cost one dimension each. All finite multiplicities are included. -/
theorem analytic_chained_fiber_zeros_dimH_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [SecondCountableTopology Y]
    (F : (Y × ℝ) → ℝ) (G : ((Y × ℝ) × ℝ) → ℝ)
    (hf : AnalyticOnNhd ℝ F univ) (hg : AnalyticOnNhd ℝ G univ) :
    dimH {p : (Y × ℝ) × ℝ |
      (F p.1 = 0 ∧ ∃ t, F (p.1.1, t) ≠ 0) ∧
      (G p = 0 ∧ ∃ t, G (p.1, t) ≠ 0)} ≤ Module.finrank ℝ Y := by
  let S : (ℕ × ℕ) → Set ((Y × ℝ) × ℝ) := fun m =>
    {p | (verticalJet F m.1 p.1 = 0 ∧ verticalJet F (m.1+1) p.1 ≠ 0) ∧
      (verticalJet G m.2 p = 0 ∧ verticalJet G (m.2+1) p ≠ 0)}
  have hS (m : ℕ × ℕ) : dimH (S m) ≤ Module.finrank ℝ Y := by
    apply regular_chained_zeros_dimH_le (verticalJet F m.1) (verticalJet G m.2) (S m)
    · exact fun _ hp => ⟨hp.1.1, hp.2.1⟩
    · exact fun p _ => ⟨analytic_verticalJet F hf m.1 p.1 (mem_univ _),
        analytic_verticalJet G hg m.2 p (mem_univ _)⟩
    · exact fun _ hp => ⟨hp.1.2, hp.2.2⟩
  have hsub : {p : (Y × ℝ) × ℝ |
      (F p.1 = 0 ∧ ∃ t, F (p.1.1, t) ≠ 0) ∧
      (G p = 0 ∧ ∃ t, G (p.1, t) ≠ 0)} ⊆ ⋃ m, S m := by
    rintro ⟨⟨y, s⟩, t⟩ ⟨⟨hzf, a, hfa⟩, ⟨hzg, b, hgb⟩⟩
    obtain ⟨m, hm, hm'⟩ := analytic_finite_contact_order (fun x => F (y, x))
      (analytic_scalar_fiber F hf y) a hfa s hzf
    obtain ⟨n, hn, hn'⟩ := analytic_finite_contact_order (fun x => G ((y, s), x))
      (analytic_scalar_fiber G hg (y, s)) b hgb t hzg
    apply mem_iUnion.mpr
    refine ⟨(m, n), ?_⟩
    change (_ ∧ _) ∧ (_ ∧ _)
    simpa only [verticalJet_eq_iteratedDeriv F hf, verticalJet_eq_iteratedDeriv G hg]
      using And.intro (And.intro hm hm') (And.intro hn hn')
  exact (dimH_mono hsub).trans (by rw [dimH_iUnion]; exact iSup_le hS)

end
end KnotRemanence
