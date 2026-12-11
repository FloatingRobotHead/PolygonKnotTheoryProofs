module

public import KnotRemanence.RegularLevelDimension
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

theorem linear_scalar_product_split {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : (Y × ℝ) →L[ℝ] ℝ) (y : Y) (t : ℝ) :
    D (y, t) = D (y, 0) + t * D (0, 1) := by
  have he : (y, t) = (y, 0) + t • ((0 : Y), (1 : ℝ)) := by ext <;> simp
  rw [he, map_add, map_smul]
  rfl

/-- The equation derivative together with the base coordinates is invertible
whenever the derivative in the single fiber direction is nonzero. -/
def scalarAugmentEquiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : (Y × ℝ) →L[ℝ] ℝ) (hd : D (0, 1) ≠ 0) : (Y × ℝ) ≃L[ℝ] (ℝ × Y) where
  toFun p := (D p, p.1)
  invFun q := (q.2, (q.1 - D (q.2, 0)) / D (0, 1))
  left_inv p := by
    rcases p with ⟨y, t⟩
    ext
    · rfl
    · change (D (y, t) - D (y, 0)) / D (0, 1) = t
      rw [linear_scalar_product_split D y t]
      field_simp [hd]
      ring
  right_inv q := by
    rcases q with ⟨t, y⟩
    ext
    · change D (y, (t - D (y, 0)) / D (0, 1)) = t
      rw [linear_scalar_product_split D y ((t - D (y, 0)) / D (0, 1))]
      field_simp [hd]
      ring
    · rfl
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  continuous_toFun := D.continuous.prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk
    ((continuous_fst.sub (D.continuous.comp (continuous_snd.prodMk continuous_const))).div_const _)

theorem scalarAugmentEquiv_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : (Y × ℝ) →L[ℝ] ℝ) (hd : D (0, 1) ≠ 0) (p : Y × ℝ) :
    scalarAugmentEquiv D hd p = (D p, p.1) := rfl

/-- A regular scalar equation over k base parameters has zero locus of
Hausdorff dimension at most k. -/
theorem regular_scalar_zero_dimH_le {k : ℕ} (F : ((Fin k → ℝ) × ℝ) → ℝ)
    (S : Set ((Fin k → ℝ) × ℝ)) (hz : ∀ p ∈ S, F p = 0)
    (ha : ∀ p ∈ S, AnalyticAt ℝ F p)
    (hv : ∀ p ∈ S, fderiv ℝ F p (0, 1) ≠ 0) : dimH S ≤ k := by
  have h := regular_level_dimH_le S (fun p => (F p, p.1)) hz (fun p hp => ?_)
  · simpa using h
  · refine ⟨scalarAugmentEquiv (fderiv ℝ F p) (hv p hp), ?_⟩
    exact (ha p hp).hasStrictFDerivAt.prodMk hasStrictFDerivAt_fst

end
end KnotRemanence
