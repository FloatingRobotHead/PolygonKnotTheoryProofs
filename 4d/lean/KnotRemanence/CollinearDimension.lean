module

public import KnotRemanence.RegularCollinearDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

theorem cross_zero_exists_ratio (d z : Fin 3 → ℝ) (hd : d ≠ 0)
    (hz : crossProduct d z = 0) : ∃ a : ℝ, ∀ i, z i = a * d i := by
  obtain ⟨c, hc⟩ : ∃ c, d c ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  refine ⟨z c / d c, fun i => ?_⟩
  have hm := cross_zero_minor d z hz i c
  field_simp [hc]
  nlinarith

def forgetCollinearRatio : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((tripleFiberCoordinate 0).prod (tripleFiberCoordinate 1)).prod
    (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ))

theorem regular_collinear_parameters_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) :
    dimH {p : (ℝ × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1 ∧ γ p.2 ≠ γ p.1.1 ∧
      γ p.2 ≠ γ p.1.2 ∧
      crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0 ∧
      secantTangentDet γ p.1 ≠ 0} ≤ 1 := by
  let S : Set (ℝ × (Fin 3 → ℝ)) :=
    {p | collinearResidual γ p = 0 ∧ p.2 2 ≠ 0 ∧ p.2 2 ≠ 1 ∧
      secantTangentDet γ (p.2 0, p.2 1) ≠ 0}
  have hsub : {p : (ℝ × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1 ∧ γ p.2 ≠ γ p.1.1 ∧
      γ p.2 ≠ γ p.1.2 ∧
      crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0 ∧
      secantTangentDet γ p.1 ≠ 0} ⊆ forgetCollinearRatio '' S := by
    rintro ⟨⟨s, t⟩, u⟩ ⟨hst, hus, hut, hc, hg⟩
    obtain ⟨a, ha⟩ := cross_zero_exists_ratio (γ t - γ s) (γ u - γ s)
      (sub_ne_zero.mpr hst) hc
    have hane0 : a ≠ 0 := by
      intro he
      apply hus
      ext i
      have h := ha i
      simp only [Pi.sub_apply, he, zero_mul] at h
      linarith
    have hane1 : a ≠ 1 := by
      intro he
      apply hut
      ext i
      have h := ha i
      simp only [Pi.sub_apply, he, one_mul] at h
      linarith
    refine ⟨(u, ![s, t, a]), ⟨?_, hane0, hane1, hg⟩, rfl⟩
    ext i
    change γ u i - (1 - a) * γ s i - a * γ t i = 0
    have h := ha i
    simp only [Pi.sub_apply] at h
    nlinarith
  exact (dimH_mono hsub).trans ((forgetCollinearRatio.lipschitzWith.dimH_image_le S).trans
    (regular_collinear_lift_dimH_le γ hγ))

/-- Distinct collinear triples on a regular nonplanar analytic curve form a
set of Hausdorff dimension at most one. Both regular and critical secants
are covered, including analytic zeros of arbitrary multiplicity. -/
theorem collinear_parameters_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) :
    dimH {p : (ℝ × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1 ∧ γ p.2 ≠ γ p.1.1 ∧
      γ p.2 ≠ γ p.1.2 ∧ sourceVelocity γ p.1.1 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0} ≤ 1 := by
  let C : Set ((ℝ × ℝ) × ℝ) := {p | γ p.1.2 ≠ γ p.1.1 ∧
    sourceVelocity γ p.1.1 ≠ 0 ∧
    crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0 ∧
    secantTangentDet γ p.1 = 0}
  let R : Set ((ℝ × ℝ) × ℝ) := {p | γ p.1.2 ≠ γ p.1.1 ∧ γ p.2 ≠ γ p.1.1 ∧
    γ p.2 ≠ γ p.1.2 ∧
    crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0 ∧
    secantTangentDet γ p.1 ≠ 0}
  have hsub : {p : (ℝ × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1 ∧ γ p.2 ≠ γ p.1.1 ∧
      γ p.2 ≠ γ p.1.2 ∧ sourceVelocity γ p.1.1 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0} ⊆ C ∪ R := by
    intro p hp
    by_cases h : secantTangentDet γ p.1 = 0
    · exact Or.inl ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2, h⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2, h⟩
  apply (dimH_mono hsub).trans
  rw [dimH_union]
  exact max_le (critical_collinear_parameters_dimH_le γ hγ hn)
    (regular_collinear_parameters_dimH_le γ hγ)

end
end KnotRemanence
