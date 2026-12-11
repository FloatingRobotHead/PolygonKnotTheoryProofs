module

public import KnotRemanence.SpatialWitness
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A checked dimension-to-projection bridge for compact bad sets.
The Hausdorff dimension bound, or a differentiable chart cover supplying it,
remains an explicit input. Compactness prevents taking closure from increasing
the dimension of a projected set. -/

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

def forgetCoordinate {n : ℕ} (j : Fin n) :
    (Fin n → ℝ) →L[ℝ] ({i : Fin n // i ≠ j} → ℝ) :=
  coordinateProjection (Function.Embedding.subtype _)

theorem stationary_finrank {n : ℕ} (j : Fin n) :
    Module.finrank ℝ ({i : Fin n // i ≠ j} → ℝ) = n - 1 := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl]

/-- The closure in the old projected-bad-set interface adds no points for a
compact bad set: a continuous image into the stationary space is compact. -/
theorem badStationary_eq_image_of_compact {n : ℕ} (B : Set (Fin n → ℝ))
    (hB : IsCompact B) (j : Fin n) : badStationary B j = forgetCoordinate j '' B := by
  change closure (forgetCoordinate j '' B) = forgetCoordinate j '' B
  exact (hB.image (forgetCoordinate j).continuous).isClosed.closure_eq

theorem compact_badStationary_dimH_le {n : ℕ} (B : Set (Fin n → ℝ))
    (hB : IsCompact B) (j : Fin n) : dimH (badStationary B j) ≤ dimH B := by
  rw [badStationary_eq_image_of_compact B hB j]
  exact (forgetCoordinate j).lipschitzWith.dimH_image_le B

theorem compact_badStationary_dense_compl {n : ℕ} (B : Set (Fin n → ℝ))
    (hB : IsCompact B) (hd : dimH B < (n - 1 : ℕ)) (j : Fin n) :
    Dense (badStationary B j)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [stationary_finrank]
  exact (compact_badStationary_dimH_le B hB j).trans_lt hd

theorem compact_badStationary_dense_of_codim_two {n : ℕ} (hn : 2 ≤ n)
    (B : Set (Fin n → ℝ)) (hB : IsCompact B) (hd : dimH B ≤ (n - 2 : ℕ)) :
    ∀ j, Dense (badStationary B j)ᶜ := by
  apply compact_badStationary_dense_compl B hB
  exact hd.trans_lt (by exact_mod_cast (show n - 2 < n - 1 by omega))

/-- A countable cover by differentiable images of k-dimensional parameter
sets supplies a Hausdorff dimension bound. No finite-fiber inference is used. -/
theorem dimH_le_of_countable_differentiable_cover {C : Type*} [Countable C] {k n : ℕ}
    (B : Set (Fin n → ℝ)) (D : C → Set (Fin k → ℝ))
    (f : C → (Fin k → ℝ) → (Fin n → ℝ)) (hf : ∀ c, DifferentiableOn ℝ (f c) (D c))
    (hcover : B ⊆ ⋃ c, f c '' D c) : dimH B ≤ k := by
  apply (dimH_mono hcover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro c
  exact ((hf c).dimH_image_le.trans (dimH_mono (subset_univ (D c)))).trans_eq
    (Real.dimH_univ_pi_fin k)

theorem compact_chart_cover_projected_dense {C : Type*} [Countable C] {k n : ℕ}
    (hkn : k < n - 1) (B : Set (Fin n → ℝ)) (hB : IsCompact B)
    (D : C → Set (Fin k → ℝ)) (f : C → (Fin k → ℝ) → (Fin n → ℝ))
    (hf : ∀ c, DifferentiableOn ℝ (f c) (D c)) (hcover : B ⊆ ⋃ c, f c '' D c) :
    ∀ j, Dense (badStationary B j)ᶜ :=
  compact_badStationary_dense_compl B hB
    ((dimH_le_of_countable_differentiable_cover B D f hf hcover).trans_lt (by exact_mod_cast hkn))

/-- Once a compact actual bad set has the n−2 Hausdorff bound, every projected
density premise in the analytic staircase theorem is discharged. -/
theorem nonplanar_staircase_paths_of_dimension {E : Type*} [Fintype E] {m n : ℕ}
    (hn : 2 ≤ n) (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (left right : E → Fin m)
    (B : Set (Fin n → ℝ)) (hB : IsCompact B) (hd : dimH B ≤ (n - 2 : ℕ))
    (hBW : B ⊆ coplanarityWalls γ n) (U : Set ((Fin m × Fin n) → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ anchors ∈ U,
      (∀ e (k : Fin (n + 1)), corner (left e) (right e) k.val anchors ∉ coplanarityWalls γ n) ∧
      (∀ e t, staircasePath (left e) (right e) anchors t ∉ B) :=
  nonplanar_exists_analytic_staircase_paths γ hγ hplane left right B hBW
    (compact_badStationary_dense_of_codim_two hn B hB hd) U hU hne

end
end KnotRemanence
