module

public import KnotRemanence.AnalyticDensity
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! The spatial-witness condition is equivalent to ordinary noncoplanarity.
This removes the need to supply a generic quadruple separately. -/

@[expose] public section
namespace KnotRemanence
open Set AffineSubspace
noncomputable section

theorem affineIndependent_nonzero_volume (p : Fin 4 → Fin 3 → ℝ)
    (hp : AffineIndependent ℝ p) :
    scalarTriple (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => p i.succ j - p 0 j
  have heq : M.det = scalarTriple (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) := by
    rw [Matrix.det_fin_three]
    simp only [M, scalarTriple, Pi.sub_apply,
      show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
    ring
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0] at hp
  have hi : LinearIndependent ℝ M := (linearIndependent_equiv threeRemainingIndices).mpr hp
  have hM := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row hi)
  rwa [heq] at hM

theorem hasSpatialWitness_of_affineSpan_top (γ : ℝ → Fin 3 → ℝ)
    (hspan : affineSpan ℝ (range γ) = ⊤) : HasSpatialWitness γ := by
  classical
  obtain ⟨s, hs, b, hb⟩ := AffineBasis.exists_affine_subbasis hspan
  let : Finite s := b.finite
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = 4 := by simpa using b.card_eq_finrank_add_one
  let e : Fin 4 ≃ s := Fintype.equivOfCardEq (by simp [hcard])
  have hmem (i : Fin 4) : (e i).val ∈ range γ := hs (e i).property
  choose a ha using hmem
  have he : b ∘ e = (fun i => γ (a i)) := by
    funext i
    change b (e i) = γ (a i)
    rw [hb]
    exact (ha i).symm
  refine ⟨a, ?_⟩
  change scalarTriple (γ (a 1) - γ (a 0)) (γ (a 2) - γ (a 0)) (γ (a 3) - γ (a 0)) ≠ 0
  apply affineIndependent_nonzero_volume (fun i => γ (a i))
  rw [← he]
  exact b.ind.comp_embedding e.toEmbedding

theorem hasSpatialWitness_iff_affineSpan_top (γ : ℝ → Fin 3 → ℝ) :
    HasSpatialWitness γ ↔ affineSpan ℝ (range γ) = ⊤ := by
  constructor
  · rintro ⟨a, ha⟩
    have hi := nonzero_volume_affineIndependent (fun i => γ (a i)) ha
    have ht : affineSpan ℝ (range (fun i => γ (a i))) = ⊤ :=
      hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
    apply top_unique
    rw [← ht]
    exact affineSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact mem_range_self (a i))
  · exact hasSpatialWitness_of_affineSpan_top γ

theorem hasSpatialWitness_iff_not_coplanar (γ : ℝ → Fin 3 → ℝ) :
    HasSpatialWitness γ ↔ ¬ Coplanar ℝ (range γ) := by
  rw [hasSpatialWitness_iff_affineSpan_top,
    affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ (Fin 3 → ℝ) (Fin 3 → ℝ),
    coplanar_iff_finrank_le_two]
  constructor
  · intro h
    have hf := congrArg (fun S : Submodule ℝ (Fin 3 → ℝ) => Module.finrank ℝ S) h
    have he : Module.finrank ℝ (vectorSpan ℝ (range γ)) = 3 := by simpa using hf
    omega
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    have hle : Module.finrank ℝ (vectorSpan ℝ (range γ)) ≤ 3 := by
      simpa using (vectorSpan ℝ (range γ)).finrank_le
    have he : Module.finrank ℝ (vectorSpan ℝ (range γ)) = 3 := by omega
    simpa using he

/-- The coplanarity-wall assumptions are discharged for every nonplanar real
analytic source, without regularity or embeddedness hypotheses. -/
theorem nonplanar_coplanarityWalls_closed_dense_compl (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) (n : ℕ) :
    IsClosed (coplanarityWalls γ n) ∧ Dense (coplanarityWalls γ n)ᶜ :=
  coplanarityWalls_closed_dense_compl γ hγ ((hasSpatialWitness_iff_not_coplanar γ).mpr hn) n

theorem nonplanar_exists_generic_configuration {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, ∀ q : Fin 4 → Fin n, Function.Injective q →
      AffineIndependent ℝ (fun k => γ (u (q k))) :=
  exists_generic_configuration γ hγ ((hasSpatialWitness_iff_not_coplanar γ).mpr hn) U hU hne

theorem nonplanar_exists_analytic_staircase_paths {E : Type*} [Fintype E] {m n : ℕ}
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) (left right : E → Fin m) (B : Set (Fin n → ℝ))
    (hB : B ⊆ coplanarityWalls γ n) (hdB : ∀ j, Dense (badStationary B j)ᶜ)
    (U : Set ((Fin m × Fin n) → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ anchors ∈ U,
      (∀ e (k : Fin (n + 1)), corner (left e) (right e) k.val anchors ∉ coplanarityWalls γ n) ∧
      (∀ e t, staircasePath (left e) (right e) anchors t ∉ B) :=
  exists_analytic_staircase_paths γ hγ ((hasSpatialWitness_iff_not_coplanar γ).mpr hn)
    left right B hB hdB U hU hne

end
end KnotRemanence
