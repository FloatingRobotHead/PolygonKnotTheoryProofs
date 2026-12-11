module

public import KnotRemanence.CriticalCollinearDimension
public import KnotRemanence.VectorFiberDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

def collinearResidual (γ : ℝ → Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  fun i => γ p.1 i - (1 - p.2 2) * γ (p.2 0) i - p.2 2 * γ (p.2 1) i

def tripleFiberCoordinate (i : Fin 3) : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))

theorem analytic_collinearResidual (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) :
    AnalyticOnNhd ℝ (collinearResidual γ) univ := by
  intro p _
  apply analyticAt_pi_iff.mpr
  intro i
  have hc (j : Fin 3) : AnalyticAt ℝ (fun q : ℝ × (Fin 3 → ℝ) => q.2 j) p :=
    (tripleFiberCoordinate j).analyticAt p
  exact (((hγ i p.1).comp analyticAt_fst).sub
    ((analyticAt_const.sub (hc 2)).mul ((hγ i (p.2 0)).comp (f := fun q : ℝ × (Fin 3 → ℝ) => q.2 0) (hc 0)))).sub
    ((hc 2).mul ((hγ i (p.2 1)).comp (f := fun q : ℝ × (Fin 3 → ℝ) => q.2 1) (hc 1)))

theorem collinearResidual_fderiv_apply (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (p v : ℝ × (Fin 3 → ℝ)) (i : Fin 3) :
    fderiv ℝ (collinearResidual γ) p v i =
      sourceVelocity γ p.1 i * v.1 +
      (p.2 2 - 1) * sourceVelocity γ (p.2 0) i * v.2 0 -
      p.2 2 * sourceVelocity γ (p.2 1) i * v.2 1 -
      (γ (p.2 1) i - γ (p.2 0) i) * v.2 2 := by
  have hc (j : Fin 3) := (tripleFiberCoordinate j).hasFDerivAt (x := p)
  have hu := (hγ i p.1).differentiableAt.hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_fst : HasFDerivAt (Prod.fst : ℝ × (Fin 3 → ℝ) → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)) p)
  have hs := (hγ i (p.2 0)).differentiableAt.hasDerivAt.comp_hasFDerivAt p (hc 0)
  have ht := (hγ i (p.2 1)).differentiableAt.hasDerivAt.comp_hasFDerivAt p (hc 1)
  have hr := (hu.sub (((hasFDerivAt_const (1 : ℝ) p).sub (hc 2)).mul hs)).sub
    ((hc 2).mul ht)
  have he := congrArg (fun D : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ => D v) hr.fderiv
  change (fderiv ℝ (fun q => collinearResidual γ q i) p) v = _ at he
  rw [fderiv_apply ((analytic_collinearResidual γ hγ) p (mem_univ _)).differentiableAt i] at he
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    sub_apply, add_apply,
    smul_apply, zero_apply,
    tripleFiberCoordinate, smul_eq_mul] at he
  change _ = _ at he
  dsimp [sourceVelocity]
  rw [he]
  dsimp
  ring

theorem collinearResidual_fiber_det (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (p : ℝ × (Fin 3 → ℝ)) :
    (vectorFiberDerivative (fderiv ℝ (collinearResidual γ) p)).det =
      p.2 2 * (p.2 2 - 1) * secantTangentDet γ (p.2 0, p.2 1) := by
  change LinearMap.det (vectorFiberDerivative (fderiv ℝ (collinearResidual γ) p)).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  simp only [Matrix.det_fin_three, LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe, vectorFiberDerivative, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, collinearResidual_fderiv_apply γ hγ]
  simp [secantTangentDet, scalarTriple]
  ring

theorem regular_collinear_lift_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) :
    dimH {p : ℝ × (Fin 3 → ℝ) | collinearResidual γ p = 0 ∧
      p.2 2 ≠ 0 ∧ p.2 2 ≠ 1 ∧ secantTangentDet γ (p.2 0, p.2 1) ≠ 0} ≤ 1 := by
  have h := regular_vector_fiber_zero_dimH_le (collinearResidual γ)
    {p : ℝ × (Fin 3 → ℝ) | collinearResidual γ p = 0 ∧
      p.2 2 ≠ 0 ∧ p.2 2 ≠ 1 ∧ secantTangentDet γ (p.2 0, p.2 1) ≠ 0}
    (fun _ hp => hp.1) (fun p _ => analytic_collinearResidual γ hγ p (mem_univ _))
    (fun p hp => by
      rw [collinearResidual_fiber_det γ hγ]
      exact mul_ne_zero (mul_ne_zero hp.2.1 (sub_ne_zero.mpr hp.2.2.1)) hp.2.2.2)
  simpa only [Module.finrank_self, Nat.cast_one] using h

end
end KnotRemanence
