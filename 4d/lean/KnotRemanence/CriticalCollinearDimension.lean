module

public import KnotRemanence.SecantTangents
public import KnotRemanence.ChainedFiberDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

def secantTangentDet (γ : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  scalarTriple (γ p.2 - γ p.1) (sourceVelocity γ p.1) (sourceVelocity γ p.2)

theorem analytic_secantTangentDet (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) :
    AnalyticOnNhd ℝ (secantTangentDet γ) univ := by
  intro p _
  have hd (i : Fin 3) := ((hγ i p.2).comp analyticAt_snd).sub
    ((hγ i p.1).comp analyticAt_fst)
  have hs (i : Fin 3) := ((hγ i p.1).deriv).comp
    (analyticAt_fst : AnalyticAt ℝ (Prod.fst : ℝ × ℝ → ℝ) p)
  have ht (i : Fin 3) := ((hγ i p.2).deriv).comp
    (analyticAt_snd : AnalyticAt ℝ (Prod.snd : ℝ × ℝ → ℝ) p)
  exact (((hd 0).mul (((hs 1).mul (ht 2)).sub ((hs 2).mul (ht 1)))).sub
    ((hd 1).mul (((hs 0).mul (ht 2)).sub ((hs 2).mul (ht 0))))).add
    ((hd 2).mul (((hs 0).mul (ht 1)).sub ((hs 1).mul (ht 0))))

def collinearPlaneEquation (γ : ℝ → Fin 3 → ℝ) (j c : Fin 3)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (γ p.1.2 c - γ p.1.1 c) * (γ p.2 j - γ p.1.1 j) -
    (γ p.1.2 j - γ p.1.1 j) * (γ p.2 c - γ p.1.1 c)

theorem analytic_collinearPlaneEquation (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (j c : Fin 3) :
    AnalyticOnNhd ℝ (collinearPlaneEquation γ j c) univ := by
  intro p _
  have hs (i : Fin 3) : AnalyticAt ℝ (fun q : (ℝ × ℝ) × ℝ => γ q.1.1 i) p := (hγ i p.1.1).comp (f := fun q : (ℝ × ℝ) × ℝ => q.1.1)
    ((analyticAt_fst : AnalyticAt ℝ (Prod.fst : ℝ × ℝ → ℝ) p.1).comp analyticAt_fst)
  have ht (i : Fin 3) : AnalyticAt ℝ (fun q : (ℝ × ℝ) × ℝ => γ q.1.2 i) p := (hγ i p.1.2).comp (f := fun q : (ℝ × ℝ) × ℝ => q.1.2)
    ((analyticAt_snd : AnalyticAt ℝ (Prod.snd : ℝ × ℝ → ℝ) p.1).comp analyticAt_fst)
  have hu (i : Fin 3) := (hγ i p.2).comp
    (analyticAt_snd : AnalyticAt ℝ (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) p)
  exact (((ht c).sub (hs c)).mul ((hu j).sub (hs j))).sub
    (((ht j).sub (hs j)).mul ((hu c).sub (hs c)))

theorem cross_zero_minor (d z : Fin 3 → ℝ) (h : crossProduct d z = 0) (j c : Fin 3) :
    d c * z j - d j * z c = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross_apply, Pi.zero_apply] at h0 h1 h2
  fin_cases j <;> fin_cases c <;> norm_num at * <;> linarith

/-- The critical part of the trisecant locus has dimension at most one.
No analytic stratification or local branch parametrization is assumed. -/
theorem critical_collinear_parameters_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) :
    dimH {p : (ℝ × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1 ∧ sourceVelocity γ p.1.1 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0 ∧
      secantTangentDet γ p.1 = 0} ≤ 1 := by
  let S (j c : Fin 3) : Set ((ℝ × ℝ) × ℝ) :=
    {p | (secantTangentDet γ p.1 = 0 ∧
        ∃ t, secantTangentDet γ (p.1.1, t) ≠ 0) ∧
      (collinearPlaneEquation γ j c p = 0 ∧
        ∃ t, collinearPlaneEquation γ j c (p.1, t) ≠ 0)}
  have hS (j c : Fin 3) : dimH (S j c) ≤ 1 := by
    simpa only [Module.finrank_self, Nat.cast_one] using analytic_chained_fiber_zeros_dimH_le
      (secantTangentDet γ) (collinearPlaneEquation γ j c)
      (analytic_secantTangentDet γ hγ) (analytic_collinearPlaneEquation γ hγ j c)
  have hsub : {p : (ℝ × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1 ∧ sourceVelocity γ p.1.1 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1) (γ p.2 - γ p.1.1) = 0 ∧
      secantTangentDet γ p.1 = 0} ⊆ ⋃ j, ⋃ c, S j c := by
    intro p hp
    have hd : γ p.1.2 - γ p.1.1 ≠ 0 := sub_ne_zero.mpr hp.1
    obtain ⟨c, hc⟩ : ∃ c, (γ p.1.2 - γ p.1.1) c ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ c := exists_ne c
    apply mem_iUnion.mpr
    refine ⟨j, mem_iUnion.mpr ⟨c, ?_⟩⟩
    refine ⟨⟨hp.2.2.2, ?_⟩, ⟨?_, ?_⟩⟩
    · exact nonplanar_secant_tangent_witness γ hγ hn (γ p.1.1)
        (sourceVelocity γ p.1.1) hp.2.1
    · exact cross_zero_minor _ _ hp.2.2.1 j c
    · obtain ⟨t, ht⟩ := nonplanar_plane_witness γ hn
        (transverseNormal (γ p.1.2 - γ p.1.1) j c)
        (transverseNormal_ne_zero _ j c hj hc)
        (normalValue (transverseNormal (γ p.1.2 - γ p.1.1) j c) (γ p.1.1))
      rw [transverse_planeEquation] at ht
      exact ⟨t, ht⟩
  apply (dimH_mono hsub).trans
  simp only [dimH_iUnion]
  exact iSup_le (fun j => iSup_le (hS j))

end
end KnotRemanence
