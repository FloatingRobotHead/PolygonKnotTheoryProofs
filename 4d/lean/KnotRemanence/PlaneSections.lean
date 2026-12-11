module

public import KnotRemanence.SpatialWitness
public import Mathlib.LinearAlgebra.CrossProduct

/-! Proper plane sections and finite fibers for geometric bad-event estimates.
The source's ordinary nonplanarity supplies the previously required nonzero
plane-equation witness. No dimension estimate is assumed or concluded here. -/

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

def normalValue (normal p : Fin 3 → ℝ) : ℝ :=
  normal 0 * p 0 + normal 1 * p 1 + normal 2 * p 2

theorem nonplanar_plane_witness (γ : ℝ → Fin 3 → ℝ)
    (hn : ¬ Coplanar ℝ (range γ)) (normal : Fin 3 → ℝ) (hN : normal ≠ 0) (offset : ℝ) :
    ∃ t, planeEquation γ normal offset t ≠ 0 := by
  by_contra h
  push Not at h
  have hspan := (hasSpatialWitness_iff_affineSpan_top γ).mp
    ((hasSpatialWitness_iff_not_coplanar γ).mpr hn)
  have hall (p : Fin 3 → ℝ) : normalValue normal p = offset := by
    have hp : p ∈ affineSpan ℝ (range γ) := by rw [hspan]; trivial
    refine affineSpan_induction hp ?_ ?_
    · intro x hx
      obtain ⟨t, rfl⟩ := hx
      exact sub_eq_zero.mp (h t)
    · intro c u v w hu hv hw
      change normalValue normal (c • (u - v) + w) = offset
      have he : normalValue normal (c • (u - v) + w) =
          c * (normalValue normal u - normalValue normal v) + normalValue normal w := by
        simp only [normalValue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [he, hu, hv, hw]
      ring
  have ho : offset = 0 := by simpa [normalValue] using (hall 0).symm
  apply hN
  funext i
  fin_cases i
  · simpa [normalValue, ho] using hall ![1, 0, 0]
  · simpa [normalValue, ho] using hall ![0, 1, 0]
  · simpa [normalValue, ho] using hall ![0, 0, 1]

theorem nonplanar_finite_plane_section (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (normal : Fin 3 → ℝ) (hN : normal ≠ 0) (offset : ℝ)
    (K : Set ℝ) (hK : IsCompact K) :
    {t ∈ K | planeEquation γ normal offset t = 0}.Finite :=
  finite_plane_section γ hγ normal offset (nonplanar_plane_witness γ hn normal hN offset) K hK

theorem independent_triple_normal_ne_zero (A B C : Fin 3 → ℝ)
    (hi : AffineIndependent ℝ ![A, B, C]) : crossProduct (B - A) (C - A) ≠ 0 := by
  apply crossProduct_ne_zero_iff_linearIndependent.mpr
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0] at hi
  have h := (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))).mpr hi
  convert h using 1
  funext i
  fin_cases i <;> rfl

theorem scalarTriple_eq_planeEquation (γ : ℝ → Fin 3 → ℝ)
    (A B C : Fin 3 → ℝ) (t : ℝ) :
    scalarTriple (B - A) (C - A) (γ t - A) =
      planeEquation γ (crossProduct (B - A) (C - A))
        (normalValue (crossProduct (B - A) (C - A)) A) t := by
  simp [scalarTriple, planeEquation, normalValue, cross_apply, Pi.sub_apply]
  ring

/-- Three independent fixed companion points determine a proper plane, so a
fourth point moving on the analytic source has only finitely many coplanarity
parameters on a compact set. The companions need not be on the source. -/
theorem finite_coplanarity_parameters (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (A B C : Fin 3 → ℝ) (hi : AffineIndependent ℝ ![A, B, C])
    (K : Set ℝ) (hK : IsCompact K) :
    {t ∈ K | scalarTriple (B - A) (C - A) (γ t - A) = 0}.Finite := by
  simp_rw [scalarTriple_eq_planeEquation]
  exact nonplanar_finite_plane_section γ hγ hn _ (independent_triple_normal_ne_zero A B C hi) _ K hK

/-- Two independent plane constraints on two separately moving source points
have a finite joint fiber. The planes may coincide. -/
theorem finite_two_plane_fiber (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (N₁ N₂ : Fin 3 → ℝ) (h₁ : N₁ ≠ 0) (h₂ : N₂ ≠ 0) (c₁ c₂ : ℝ)
    (K₁ K₂ : Set ℝ) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {p : ℝ × ℝ | p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧
      planeEquation γ N₁ c₁ p.1 = 0 ∧ planeEquation γ N₂ c₂ p.2 = 0}.Finite := by
  apply ((nonplanar_finite_plane_section γ hγ hn N₁ h₁ c₁ K₁ hK₁).prod
    (nonplanar_finite_plane_section γ hγ hn N₂ h₂ c₂ K₂ hK₂)).subset
  exact fun p hp => ⟨⟨hp.1, hp.2.2.1⟩, ⟨hp.2.1, hp.2.2.2⟩⟩

/-- Once an incident tangent plane is fixed, every finite tuple of companion
source points in that plane has only finitely many choices on compact sets.
Tangency is not needed for this fiber statement. -/
theorem finite_plane_companion_tuples {I : Type*} [Fintype I]
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) (normal : Fin 3 → ℝ) (hN : normal ≠ 0) (offset : ℝ)
    (K : I → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    {u : I → ℝ | ∀ i, u i ∈ K i ∧ planeEquation γ normal offset (u i) = 0}.Finite := by
  simpa [Set.pi] using Set.Finite.pi (fun i => nonplanar_finite_plane_section γ hγ hn normal hN offset (K i) (hK i))

end
end KnotRemanence
