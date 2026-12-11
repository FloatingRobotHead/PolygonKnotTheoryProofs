module

public import KnotRemanence.IndependentFiberDimension
public import KnotRemanence.TangentPlanes

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

theorem analytic_parametric_planeEquation {k : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (N : (Fin k → ℝ) → Fin 3 → ℝ) (offset : (Fin k → ℝ) → ℝ)
    (hN : ∀ i y, AnalyticAt ℝ (fun z => N z i) y)
    (ho : ∀ y, AnalyticAt ℝ offset y) :
    AnalyticOnNhd ℝ (fun p : (Fin k → ℝ) × ℝ =>
      planeEquation γ (N p.1) (offset p.1) p.2) univ := by
  intro p hp
  have hprod (i : Fin 3) := ((hN i p.1).comp analyticAt_fst).mul
    ((hγ i p.2).comp analyticAt_snd)
  exact (((hprod 0).add (hprod 1)).add (hprod 2)).sub ((ho p.1).comp analyticAt_fst)

/-- Arbitrarily many independent companion points in analytic families of proper
planes add no Hausdorff dimension beyond the plane-family parameters. -/
theorem nonplanar_plane_incidence_dimH_le {k r : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (N : Fin r → (Fin k → ℝ) → Fin 3 → ℝ)
    (offset : Fin r → (Fin k → ℝ) → ℝ)
    (hN : ∀ j i y, AnalyticAt ℝ (fun z => N j z i) y)
    (ho : ∀ j y, AnalyticAt ℝ (offset j) y) :
    dimH {p : (Fin k → ℝ) × (Fin r → ℝ) | ∀ i,
      N i p.1 ≠ 0 ∧ planeEquation γ (N i p.1) (offset i p.1) (p.2 i) = 0} ≤ k := by
  refine (dimH_mono ?_).trans (analytic_independent_fiber_zeros_dimH_le
    (fun i p => planeEquation γ (N i p.1) (offset i p.1) p.2)
    (fun i => analytic_parametric_planeEquation γ hγ (N i) (offset i) (hN i) (ho i)))
  intro p hp i
  exact ⟨(hp i).2, nonplanar_plane_witness γ hn (N i p.1) (hp i).1 (offset i p.1)⟩

end
end KnotRemanence
