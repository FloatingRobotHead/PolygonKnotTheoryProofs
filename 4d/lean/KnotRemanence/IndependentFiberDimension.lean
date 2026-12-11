module

public import KnotRemanence.AnalyticFiberDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

/-- A diagonal fiber Jacobian, augmented by the base coordinates. -/
def independentAugmentEquiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} (D : Fin r → (Y × ℝ) →L[ℝ] ℝ) (hd : ∀ i, D i (0, 1) ≠ 0) :
    (Y × (Fin r → ℝ)) ≃L[ℝ] ((Fin r → ℝ) × Y) where
  toFun p := (fun i => D i (p.1, p.2 i), p.1)
  invFun q := (q.2, fun i => (q.1 i - D i (q.2, 0)) / D i (0, 1))
  left_inv p := by
    rcases p with ⟨y, x⟩
    apply Prod.ext
    · rfl
    · funext i
      change (D i (y, x i) - D i (y, 0)) / D i (0, 1) = x i
      rw [linear_scalar_product_split (D i) y (x i)]
      field_simp [hd i]
      ring
  right_inv q := by
    rcases q with ⟨t, y⟩
    apply Prod.ext
    · funext i
      change D i (y, (t i - D i (y, 0)) / D i (0, 1)) = t i
      rw [linear_scalar_product_split (D i) y ((t i - D i (y, 0)) / D i (0, 1))]
      field_simp [hd i]
      ring
    · rfl
  map_add' p q := by
    apply Prod.ext
    · funext i
      exact (D i).map_add (p.1, p.2 i) (q.1, q.2 i)
    · rfl
  map_smul' c p := by
    apply Prod.ext
    · funext i
      exact (D i).map_smul c (p.1, p.2 i)
    · rfl
  continuous_toFun := (continuous_pi (fun i => (D i).continuous.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))).prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk (continuous_pi (fun i =>
    (((continuous_apply i).comp continuous_fst).sub
      ((D i).continuous.comp (continuous_snd.prodMk continuous_const))).div_const _))

theorem independentAugmentEquiv_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} (D : Fin r → (Y × ℝ) →L[ℝ] ℝ) (hd : ∀ i, D i (0, 1) ≠ 0)
    (p : Y × (Fin r → ℝ)) :
    independentAugmentEquiv D hd p = (fun i => D i (p.1, p.2 i), p.1) := rfl

/-- Independent regular scalar equations have the dimension of their shared base. -/
theorem regular_independent_zeros_dimH_le {k r : ℕ}
    (F : Fin r → ((Fin k → ℝ) × ℝ) → ℝ) (S : Set ((Fin k → ℝ) × (Fin r → ℝ)))
    (hz : ∀ p ∈ S, ∀ i, F i (p.1, p.2 i) = 0)
    (ha : ∀ p ∈ S, ∀ i, AnalyticAt ℝ (F i) (p.1, p.2 i))
    (hv : ∀ p ∈ S, ∀ i, fderiv ℝ (F i) (p.1, p.2 i) (0, 1) ≠ 0) :
    dimH S ≤ k := by
  have h := regular_level_dimH_le S (fun p => (fun i => F i (p.1, p.2 i), p.1))
    (fun p hp => funext (hz p hp)) (fun p hp => ?_)
  · simpa using h
  · refine ⟨independentAugmentEquiv (fun i => fderiv ℝ (F i) (p.1, p.2 i))
      (hv p hp), ?_⟩
    have hi : ∀ i : Fin r, HasStrictFDerivAt (fun q : (Fin k → ℝ) × (Fin r → ℝ) =>
        F i (q.1, q.2 i))
        ((fderiv ℝ (F i) (p.1, p.2 i)).comp
          ((ContinuousLinearMap.fst ℝ _ _).prod
            ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))) p := by
      intro i
      exact (ha p hp i).hasStrictFDerivAt.comp p
        (hasStrictFDerivAt_fst.prodMk
          (((ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).hasStrictFDerivAt).comp p hasStrictFDerivAt_snd))
    exact (hasStrictFDerivAt_pi.mpr hi).prodMk hasStrictFDerivAt_fst

/-- The simultaneous root locus of finitely many independent nontrivial analytic
fibers has Hausdorff dimension at most the dimension of the shared base. -/
theorem analytic_independent_fiber_zeros_dimH_le {k r : ℕ}
    (F : Fin r → ((Fin k → ℝ) × ℝ) → ℝ) (ha : ∀ i, AnalyticOnNhd ℝ (F i) univ) :
    dimH {p : (Fin k → ℝ) × (Fin r → ℝ) |
      ∀ i, F i (p.1, p.2 i) = 0 ∧ ∃ t, F i (p.1, t) ≠ 0} ≤ k := by
  let S : (Fin r → ℕ) → Set ((Fin k → ℝ) × (Fin r → ℝ)) := fun m =>
    {p | ∀ i, verticalJet (F i) (m i) (p.1, p.2 i) = 0 ∧
      verticalJet (F i) (m i + 1) (p.1, p.2 i) ≠ 0}
  have hS : ∀ m, dimH (S m) ≤ k := by
    intro m
    exact regular_independent_zeros_dimH_le (fun i => verticalJet (F i) (m i)) (S m)
      (fun p hp i => (hp i).1)
      (fun p _ i => analytic_verticalJet (F i) (ha i) (m i) _ (mem_univ _))
      (fun p hp i => (hp i).2)
  have hsub : {p : (Fin k → ℝ) × (Fin r → ℝ) |
      ∀ i, F i (p.1, p.2 i) = 0 ∧ ∃ t, F i (p.1, t) ≠ 0} ⊆ ⋃ m, S m := by
    intro p hp
    have hi : ∀ i, ∃ m : ℕ, verticalJet (F i) m (p.1, p.2 i) = 0 ∧
        verticalJet (F i) (m + 1) (p.1, p.2 i) ≠ 0 := by
      intro i
      obtain ⟨z, hz⟩ := (hp i).2
      obtain ⟨m, hm, hm'⟩ := analytic_finite_contact_order (fun t => F i (p.1, t))
        (analytic_scalar_fiber (F i) (ha i) p.1) z hz (p.2 i) (hp i).1
      exact ⟨m, by simpa only [verticalJet_eq_iteratedDeriv (F i) (ha i)] using (And.intro hm hm')⟩
    choose m hm using hi
    exact mem_iUnion.mpr ⟨m, hm⟩
  exact (dimH_mono hsub).trans (by rw [dimH_iUnion]; exact iSup_le hS)

end
end KnotRemanence
