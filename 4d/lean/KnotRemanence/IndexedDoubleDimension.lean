module

public import KnotRemanence.IndexedCriticalDimension
public import Mathlib.Data.Set.Card

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

theorem analytic_companion_volume {I : Type*} [Fintype I]
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (a : Fin 3 → I) : AnalyticOnNhd ℝ
      (fun p : (I → ℝ) × ℝ => scalarTriple (γ (p.1 (a 1)) - γ (p.1 (a 0)))
        (γ (p.1 (a 2)) - γ (p.1 (a 0))) (γ p.2 - γ (p.1 (a 0)))) univ := by
  intro p _
  have hc (j i : Fin 3) : AnalyticAt ℝ
      (fun q : (I → ℝ) × ℝ => γ (q.1 (a j)) i) p :=
    (hγ i _).comp (f := fun q : (I → ℝ) × ℝ => q.1 (a j))
      (((ContinuousLinearMap.proj (a j) : (I → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst)
  have ht (i : Fin 3) : AnalyticAt ℝ (fun q : (I → ℝ) × ℝ => γ q.2 i) p :=
    (hγ i _).comp analyticAt_snd
  have h1 (i : Fin 3) := (hc 1 i).sub (hc 0 i)
  have h2 (i : Fin 3) := (hc 2 i).sub (hc 0 i)
  have h3 (i : Fin 3) := (ht i).sub (hc 0 i)
  exact (((h1 0).mul (((h2 1).mul (h3 2)).sub ((h2 2).mul (h3 1)))).sub
    ((h1 1).mul (((h2 0).mul (h3 2)).sub ((h2 2).mul (h3 0))))).add
    ((h1 2).mul (((h2 0).mul (h3 1)).sub ((h2 1).mul (h3 0))))

theorem independent_companion_dimH_le {I : Type*} [Fintype I] {r : ℕ}
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) (a : Fin r → Fin 3 → I) :
    dimH {p : (I → ℝ) × (Fin r → ℝ) | ∀ i,
      crossProduct (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
        (γ (p.1 (a i 2)) - γ (p.1 (a i 0))) ≠ 0 ∧
      scalarTriple (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
        (γ (p.1 (a i 2)) - γ (p.1 (a i 0))) (γ (p.2 i) - γ (p.1 (a i 0))) = 0} ≤
      Module.finrank ℝ (I → ℝ) := by
  apply (dimH_mono ?_).trans (analytic_independent_fiber_zeros_dimH_le_of_base (Y := I → ℝ)
    (fun i p => scalarTriple (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
      (γ (p.1 (a i 2)) - γ (p.1 (a i 0))) (γ p.2 - γ (p.1 (a i 0))))
    (fun i => analytic_companion_volume γ hγ (a i)))
  intro p hp i
  refine ⟨(hp i).2, ?_⟩
  obtain ⟨t,ht⟩ := nonplanar_plane_witness γ hn _ (hp i).1
    (normalValue (crossProduct (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
      (γ (p.1 (a i 2)) - γ (p.1 (a i 0)))) (γ (p.1 (a i 0))))
  exact ⟨t, by simpa only [scalarTriple_eq_planeEquation] using ht⟩

def exclusiveDoubleLocus {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (q r : Fin 4 → Fin n) : Set (Fin n → ℝ) :=
  {u | tripleNormal γ (fun i : Fin 3 => q i.castSucc) u ≠ 0 ∧
    tripleNormal γ (fun i : Fin 3 => r i.castSucc) u ≠ 0 ∧
    configurationVolume γ q u = 0 ∧ configurationVolume γ r u = 0}

theorem exclusive_double_dimH_le {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (q r : Fin 4 → Fin n) (hq : Function.Injective q) (hr : Function.Injective r)
    (hqr : ∀ k, q k ≠ r 3) (hrq : ∀ k, r k ≠ q 3) :
    dimH (exclusiveDoubleLocus γ q r) ≤ (n-2 : ℕ) := by
  let b : Fin 2 → Fin n := ![q 3,r 3]
  have hb : Function.Injective b := by
    intro i j he
    fin_cases i <;> fin_cases j <;> norm_num [b] at he ⊢
    · exact False.elim (hqr 3 he)
    · exact False.elim (hqr 3 he.symm)
  let I := {i : Fin n // i ∉ range b}
  have hqb (k : Fin 3) : q k.castSucc ∉ range b := by
    rintro ⟨j,hj⟩
    fin_cases j
    · exact (hq.ne (Fin.castSucc_ne_last k)) (by simpa [b] using hj.symm)
    · exact hqr k.castSucc (by simpa [b] using hj.symm)
  have hrb (k : Fin 3) : r k.castSucc ∉ range b := by
    rintro ⟨j,hj⟩
    fin_cases j
    · exact hrq k.castSucc (by simpa [b] using hj.symm)
    · exact (hr.ne (Fin.castSucc_ne_last k)) (by simpa [b] using hj.symm)
  let a : Fin 2 → Fin 3 → I := fun j k =>
    if j = 0 then ⟨q k.castSucc, hqb k⟩ else ⟨r k.castSucc, hrb k⟩
  let S : Set ((I → ℝ) × (Fin 2 → ℝ)) := {p | ∀ i,
      crossProduct (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
        (γ (p.1 (a i 2)) - γ (p.1 (a i 0))) ≠ 0 ∧
      scalarTriple (γ (p.1 (a i 1)) - γ (p.1 (a i 0)))
        (γ (p.1 (a i 2)) - γ (p.1 (a i 0))) (γ (p.2 i) - γ (p.1 (a i 0))) = 0}
  let e := splitCoordinates b hb
  have hsub : exclusiveDoubleLocus γ q r ⊆ e.symm '' S := by
    intro u hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    intro i
    fin_cases i
    · exact ⟨hu.1, hu.2.2.1⟩
    · exact ⟨hu.2.1, hu.2.2.2⟩
  calc
    _ ≤ dimH (e.symm '' S) := dimH_mono hsub
    _ ≤ dimH S := e.symm.toContinuousLinearMap.lipschitzWith.dimH_image_le S
    _ ≤ Module.finrank ℝ (I → ℝ) := independent_companion_dimH_le γ hγ hn a
    _ = (n-2 : ℕ) := by rw [passive_coordinate_finrank b hb]

theorem distinct_quadruples_exclusive {n : ℕ} (q r : Fin 4 → Fin n)
    (hq : Function.Injective q) (hr : Function.Injective r) (hne : range q ≠ range r) :
    ∃ i j : Fin 4, q i ∉ range r ∧ r j ∉ range q := by
  have he (a b : Fin 4 → Fin n) (ha : Function.Injective a) (hb : Function.Injective b)
      (h : range a ≠ range b) : ∃ i, a i ∉ range b := by
    by_contra hh
    push Not at hh
    apply h
    apply Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i,rfl⟩; exact hh i)
    · simp [Set.ncard_range_of_injective ha, Set.ncard_range_of_injective hb]
  obtain ⟨i,hi⟩ := he q r hq hr hne
  obtain ⟨j,hj⟩ := he r q hr hq (Ne.symm hne)
  exact ⟨i,j,hi,hj⟩


theorem localized_double_dimH_le {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (K : Set (Fin n → ℝ)) (hi : ∀ u ∈ K, Function.Injective (fun i => γ (u i)))
    (hv : ∀ u ∈ K, ∀ i, sourceVelocity γ (u i) ≠ 0) :
    dimH (K ∩ doubleConfigurations γ n) ≤ (n-2 : ℕ) := by
  let S (p : QuadrupleIndex n × QuadrupleIndex n) : Set (Fin n → ℝ) :=
    {u | (∀ k, p.1.val k ≠ p.2.val 3) ∧ (∀ k, p.2.val k ≠ p.1.val 3) ∧
      u ∈ exclusiveDoubleLocus γ p.1.val p.2.val}
  have hS (p : QuadrupleIndex n × QuadrupleIndex n) : dimH (S p) ≤ (n-2 : ℕ) := by
    by_cases hqr : ∀ k, p.1.val k ≠ p.2.val 3
    · by_cases hrq : ∀ k, p.2.val k ≠ p.1.val 3
      · exact (dimH_mono (s := S p) (t := exclusiveDoubleLocus γ p.1.val p.2.val) (fun _ hu => hu.2.2)).trans
          (exclusive_double_dimH_le γ hγ hn p.1.val p.2.val p.1.property p.2.property hqr hrq)
      · have he : S p = ∅ := by ext u; simp [S,hrq]
        simp [he]
    · have he : S p = ∅ := by ext u; simp [S,hqr]
      simp [he]
  have hsub : K ∩ doubleConfigurations γ n ⊆ (K ∩ collinearConfigurations γ n) ∪ ⋃ p, S p := by
    intro u hu
    by_cases hc : u ∈ collinearConfigurations γ n
    · exact Or.inl ⟨hu.1,hc⟩
    apply Or.inr
    obtain ⟨p,hp⟩ := mem_iUnion.mp hu.2
    obtain ⟨i,j,hi,hj⟩ := distinct_quadruples_exclusive p.val.1.val p.val.2.val
      p.val.1.property p.val.2.property p.property
    let q := swapLast p.val.1.val i
    let r := swapLast p.val.2.val j
    have hq := swapLast_injective p.val.1.val p.val.1.property i
    have hr := swapLast_injective p.val.2.val p.val.2.property j
    apply mem_iUnion.mpr
    refine ⟨(⟨q,hq⟩,⟨r,hr⟩), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k he
      apply hj
      rw [← swapLast_range p.val.1.val i]
      exact ⟨k, by simpa only [r, swapLast_last] using he⟩
    · intro k he
      apply hi
      rw [← swapLast_range p.val.2.val j]
      exact ⟨k, by simpa only [q, swapLast_last] using he⟩
    · exact off_collinear_normal_ne_zero γ u hc _ (hq.comp (Fin.castSucc_injective 3))
    · exact off_collinear_normal_ne_zero γ u hc _ (hr.comp (Fin.castSucc_injective 3))
    · exact (configurationVolume_swapLast_zero_iff γ p.val.1.val i u).mpr hp.1
    · exact (configurationVolume_swapLast_zero_iff γ p.val.2.val j u).mpr hp.2
  apply (dimH_mono hsub).trans
  rw [dimH_union]
  apply max_le (localized_collinear_dimH_le γ hγ hn K hi hv)
  rw [dimH_iUnion]
  exact iSup_le hS

/-- All actual geometric bad configurations have codimension at least two on
regions of distinct regular source points. This discharges the dimension input
of the earlier generic-path construction. -/
theorem localized_badConfigurations_dimH_le {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (K : Set (Fin n → ℝ)) (hi : ∀ u ∈ K, Function.Injective (fun i => γ (u i)))
    (hv : ∀ u ∈ K, ∀ i, sourceVelocity γ (u i) ≠ 0) :
    dimH (localizedBadConfigurations γ K) ≤ (n-2 : ℕ) := by
  have he : localizedBadConfigurations γ K =
      ((K ∩ collinearConfigurations γ n) ∪ (K ∩ doubleConfigurations γ n)) ∪
        (K ∩ criticalConfigurations γ n) := by
    ext u
    simp only [localizedBadConfigurations, badConfigurations, mem_inter_iff, mem_union]
    tauto
  rw [he, dimH_union, dimH_union]
  exact max_le (max_le (localized_collinear_dimH_le γ hγ hn K hi hv)
    (localized_double_dimH_le γ hγ hn K hi hv)) (localized_critical_dimH_le γ hγ hn K hi hv)

end
end KnotRemanence
