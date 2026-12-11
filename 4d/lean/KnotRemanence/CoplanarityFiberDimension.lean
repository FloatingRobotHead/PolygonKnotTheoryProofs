module

public import KnotRemanence.PlaneIncidenceDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

theorem analytic_coplanarity_fiber {k : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (a : Fin 3 → Fin k) :
    AnalyticOnNhd ℝ (fun p : (Fin k → ℝ) × ℝ =>
      scalarTriple (γ (p.1 (a 1)) - γ (p.1 (a 0)))
        (γ (p.1 (a 2)) - γ (p.1 (a 0))) (γ p.2 - γ (p.1 (a 0)))) univ := by
  intro p hp
  have hc (j i : Fin 3) : AnalyticAt ℝ
      (fun q : (Fin k → ℝ) × ℝ => γ (q.1 (a j)) i) p :=
    (hγ i _).comp (((ContinuousLinearMap.proj (a j) : (Fin k → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst)
  have ht (i : Fin 3) : AnalyticAt ℝ (fun q : (Fin k → ℝ) × ℝ => γ q.2 i) p :=
    (hγ i _).comp analyticAt_snd
  have h1 (i : Fin 3) := (hc 1 i).sub (hc 0 i)
  have h2 (i : Fin 3) := (hc 2 i).sub (hc 0 i)
  have h3 (i : Fin 3) := (ht i).sub (hc 0 i)
  exact (((h1 0).mul (((h2 1).mul (h3 2)).sub ((h2 2).mul (h3 1)))).sub
    ((h1 1).mul (((h2 0).mul (h3 2)).sub ((h2 2).mul (h3 0))))).add
    ((h1 2).mul (((h2 0).mul (h3 1)).sub ((h2 1).mul (h3 0))))

/-- Each independent moving vertex constrained to the plane of a stationary
noncollinear triple costs one dimension, including at tangential intersections. -/
theorem independent_coplanarity_dimH_le {k r : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (a : Fin r → Fin 3 → Fin k) :
    dimH {p : (Fin k → ℝ) × (Fin r → ℝ) | ∀ i,
      AffineIndependent ℝ ![γ (p.1 (a i 0)), γ (p.1 (a i 1)), γ (p.1 (a i 2))] ∧
      scalarTriple (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
        (γ (p.1 (a i 2)) - γ (p.1 (a i 0))) (γ (p.2 i) - γ (p.1 (a i 0))) = 0} ≤ k := by
  refine (dimH_mono ?_).trans (analytic_independent_fiber_zeros_dimH_le
    (fun i p => scalarTriple (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
      (γ (p.1 (a i 2)) - γ (p.1 (a i 0))) (γ p.2 - γ (p.1 (a i 0))))
    (fun i => analytic_coplanarity_fiber γ hγ (a i)))
  intro p hp i
  refine ⟨(hp i).2, ?_⟩
  have hN := independent_triple_normal_ne_zero _ _ _ (hp i).1
  obtain ⟨t, ht⟩ := nonplanar_plane_witness γ hn _ hN
    (normalValue (crossProduct (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
      (γ (p.1 (a i 2)) - γ (p.1 (a i 0)))) (γ (p.1 (a i 0))))
  exact ⟨t, by simpa only [scalarTriple_eq_planeEquation] using ht⟩

end
end KnotRemanence
