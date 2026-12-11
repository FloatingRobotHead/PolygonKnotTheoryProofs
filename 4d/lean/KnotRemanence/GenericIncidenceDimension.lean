module

public import KnotRemanence.IndependentFiberDimension
public import KnotRemanence.PlaneIncidenceDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [SecondCountableTopology Y]

theorem regular_independent_zeros_dimH_le_of_base {r : ℕ}
    (F : Fin r → (Y × ℝ) → ℝ) (S : Set (Y × (Fin r → ℝ)))
    (hz : ∀ p ∈ S, ∀ i, F i (p.1, p.2 i) = 0)
    (ha : ∀ p ∈ S, ∀ i, AnalyticAt ℝ (F i) (p.1, p.2 i))
    (hv : ∀ p ∈ S, ∀ i, fderiv ℝ (F i) (p.1, p.2 i) (0, 1) ≠ 0) :
    dimH S ≤ Module.finrank ℝ Y := by
  have h := regular_level_dimH_le S (fun p => (fun i => F i (p.1, p.2 i), p.1))
    (fun p hp => funext (hz p hp)) (fun p hp => ?_)
  · simpa using h
  · refine ⟨independentAugmentEquiv (fun i => fderiv ℝ (F i) (p.1, p.2 i))
      (hv p hp), ?_⟩
    have hi : ∀ i : Fin r, HasStrictFDerivAt (fun q : Y × (Fin r → ℝ) =>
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
theorem analytic_independent_fiber_zeros_dimH_le_of_base {r : ℕ}
    (F : Fin r → (Y × ℝ) → ℝ) (ha : ∀ i, AnalyticOnNhd ℝ (F i) univ) :
    dimH {p : Y × (Fin r → ℝ) |
      ∀ i, F i (p.1, p.2 i) = 0 ∧ ∃ t, F i (p.1, t) ≠ 0} ≤ Module.finrank ℝ Y := by
  let S : (Fin r → ℕ) → Set (Y × (Fin r → ℝ)) := fun m =>
    {p | ∀ i, verticalJet (F i) (m i) (p.1, p.2 i) = 0 ∧
      verticalJet (F i) (m i + 1) (p.1, p.2 i) ≠ 0}
  have hS : ∀ m, dimH (S m) ≤ Module.finrank ℝ Y := by
    intro m
    exact regular_independent_zeros_dimH_le_of_base (fun i => verticalJet (F i) (m i)) (S m)
      (fun p hp i => (hp i).1)
      (fun p _ i => analytic_verticalJet (F i) (ha i) (m i) _ (mem_univ _))
      (fun p hp i => (hp i).2)
  have hsub : {p : Y × (Fin r → ℝ) |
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


omit [FiniteDimensional ℝ Y] [SecondCountableTopology Y] in
theorem analytic_parametric_planeEquation_of_base (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (N : Y → Fin 3 → ℝ) (offset : Y → ℝ)
    (hN : ∀ i y, AnalyticAt ℝ (fun z => N z i) y)
    (ho : ∀ y, AnalyticAt ℝ offset y) :
    AnalyticOnNhd ℝ (fun p : Y × ℝ =>
      planeEquation γ (N p.1) (offset p.1) p.2) univ := by
  intro p hp
  have hprod (i : Fin 3) := ((hN i p.1).comp analyticAt_fst).mul
    ((hγ i p.2).comp analyticAt_snd)
  exact (((hprod 0).add (hprod 1)).add (hprod 2)).sub ((ho p.1).comp analyticAt_fst)

/-- Arbitrarily many independent companion points in analytic families of proper
planes add no Hausdorff dimension beyond the plane-family parameters. -/
theorem nonplanar_plane_incidence_dimH_le_of_base {r : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (N : Fin r → Y → Fin 3 → ℝ)
    (offset : Fin r → Y → ℝ)
    (hN : ∀ j i y, AnalyticAt ℝ (fun z => N j z i) y)
    (ho : ∀ j y, AnalyticAt ℝ (offset j) y) :
    dimH {p : Y × (Fin r → ℝ) | ∀ i,
      N i p.1 ≠ 0 ∧ planeEquation γ (N i p.1) (offset i p.1) (p.2 i) = 0} ≤ Module.finrank ℝ Y := by
  refine (dimH_mono ?_).trans (analytic_independent_fiber_zeros_dimH_le_of_base
    (fun i p => planeEquation γ (N i p.1) (offset i p.1) p.2)
    (fun i => analytic_parametric_planeEquation_of_base γ hγ (N i) (offset i) (hN i) (ho i)))
  intro p hp i
  exact ⟨(hp i).2, nonplanar_plane_witness γ hn (N i p.1) (hp i).1 (offset i p.1)⟩


end
end KnotRemanence
