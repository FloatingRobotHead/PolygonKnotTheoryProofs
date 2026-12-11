module

public import KnotRemanence.ScalarRegularLevels
public import KnotRemanence.FiniteContact
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

/-- Successive derivatives in the single fiber variable, retaining all base parameters. -/
def verticalJet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : (Y × ℝ) → ℝ) : ℕ → (Y × ℝ) → ℝ
  | 0 => F
  | m + 1 => fun p => fderiv ℝ (verticalJet F m) p (0, 1)

theorem analytic_verticalJet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : (Y × ℝ) → ℝ) (ha : AnalyticOnNhd ℝ F univ) (m : ℕ) :
    AnalyticOnNhd ℝ (verticalJet F m) univ := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    intro p hp
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : Y), (1 : ℝ))).analyticAt _).comp
      (ih p hp).fderiv

theorem analytic_scalar_fiber {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : (Y × ℝ) → ℝ) (ha : AnalyticOnNhd ℝ F univ) (y : Y) :
    AnalyticOnNhd ℝ (fun t => F (y, t)) univ := by
  intro t ht
  exact (ha (y, t) (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)

theorem verticalJet_eq_iteratedDeriv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (F : (Y × ℝ) → ℝ) (ha : AnalyticOnNhd ℝ F univ)
    (m : ℕ) (y : Y) (t : ℝ) :
    verticalJet F m (y, t) = iteratedDeriv m (fun s => F (y, s)) t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    have he : (fun s => verticalJet F m (y, s)) =
        iteratedDeriv m (fun s => F (y, s)) := funext ih
    have hd := ((analytic_verticalJet F ha m (y, t) (mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    rw [iteratedDeriv_succ, ← he]
    exact hd.deriv.symm

/-- Nontrivial analytic fibers have root locus of dimension at most that of
the base. This includes roots of arbitrary finite multiplicity. -/
theorem analytic_nontrivial_fiber_zero_dimH_le {k : ℕ}
    (F : ((Fin k → ℝ) × ℝ) → ℝ) (ha : AnalyticOnNhd ℝ F univ) :
    dimH {p | F p = 0 ∧ ∃ t, F (p.1, t) ≠ 0} ≤ k := by
  let S : ℕ → Set ((Fin k → ℝ) × ℝ) :=
    fun m => {p | verticalJet F m p = 0 ∧ verticalJet F (m + 1) p ≠ 0}
  have hS : ∀ m, dimH (S m) ≤ k := by
    intro m
    exact regular_scalar_zero_dimH_le (verticalJet F m) (S m)
      (fun _ hp => hp.1) (fun p _ => analytic_verticalJet F ha m p (mem_univ _))
      (fun _ hp => hp.2)
  have hsub : {p | F p = 0 ∧ ∃ t, F (p.1, t) ≠ 0} ⊆ ⋃ m, S m := by
    rintro ⟨y, t⟩ ⟨hz, z, hne⟩
    obtain ⟨m, hm, hm'⟩ := analytic_finite_contact_order (fun s => F (y, s))
      (analytic_scalar_fiber F ha y) z hne t hz
    exact mem_iUnion.mpr ⟨m, by
      change verticalJet F m (y, t) = 0 ∧ verticalJet F (m + 1) (y, t) ≠ 0
      simpa only [verticalJet_eq_iteratedDeriv F ha] using And.intro hm hm'⟩
  exact (dimH_mono hsub).trans (by rw [dimH_iUnion]; exact iSup_le hS)

end
end KnotRemanence
