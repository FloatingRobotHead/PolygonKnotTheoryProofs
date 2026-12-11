module

public import KnotRemanence.PlaneSections
public import Mathlib.Analysis.Analytic.Order

/-! Finite contact order, including tangential plane intersections.
This is a possible input for a future implicit-function chart construction.
It does not assert that the full root locus is already covered by such charts. -/

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology

/-- At a zero of a globally analytic nonzero function, some derivative level
vanishes while the next level does not. Infinite-order contact is excluded by
analytic continuation. -/
theorem analytic_finite_contact_order (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (z : ℝ) (hz : f z ≠ 0) (x : ℝ) (hx : f x = 0) :
    ∃ m : ℕ, iteratedDeriv m f x = 0 ∧ iteratedDeriv (m + 1) f x ≠ 0 := by
  have hfin : analyticOrderAt f x ≠ ⊤ := by
    intro ht
    have he := analyticOrderAt_eq_top.mp ht
    exact hz (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ x) he (mem_univ z))
  have ho : analyticOrderAt f x = (analyticOrderNatAt f x : ℕ) :=
    (Nat.cast_analyticOrderNatAt hfin).symm
  have hd := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf x (mem_univ x))).mp ho
  cases hn : analyticOrderNatAt f x with
  | zero =>
    have hne := hd.2
    simp only [hn, iteratedDeriv_zero] at hne
    exact False.elim (hne hx)
  | succ m =>
    refine ⟨m, hd.1 m (by omega), ?_⟩
    simpa only [hn, Nat.succ_eq_add_one] using hd.2

/-- Every intersection with a proper plane has finite contact order, even
when the first derivative vanishes. Compactness is unnecessary for this local
statement. -/
theorem nonplanar_plane_finite_contact_order (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (N : Fin 3 → ℝ) (hN : N ≠ 0) (offset x : ℝ) (hx : planeEquation γ N offset x = 0) :
    ∃ m : ℕ, iteratedDeriv m (planeEquation γ N offset) x = 0 ∧
      iteratedDeriv (m + 1) (planeEquation γ N offset) x ≠ 0 := by
  obtain ⟨z, hz⟩ := nonplanar_plane_witness γ hn N hN offset
  exact analytic_finite_contact_order _ (analytic_planeEquation γ hγ N offset) z hz x hx

end KnotRemanence
