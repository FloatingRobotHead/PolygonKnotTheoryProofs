module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-! Analytic finite-event results for paths on a fixed source.
These do not assert transversality or exclusion of simultaneous events. -/

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology

theorem analytic_finite_zeros (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (z : ℝ) (hz : f z ≠ 0) (K : Set ℝ) (hK : IsCompact K) :
    {t ∈ K | f t = 0}.Finite := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact False.elim (hz (h (mem_univ z)))
  · have hc : {t | f t ≠ 0} ∈ codiscreteWithin K :=
      (codiscreteWithin_mono (subset_univ K)) h
    apply (hK.finite_sdiff_of_mem_codiscreteWithin hc).subset
    intro t ht
    exact ⟨ht.1, by simpa using ht.2⟩

/-- A plane equation evaluated along a source in three-dimensional space. -/
def planeEquation (γ : ℝ → Fin 3 → ℝ) (normal : Fin 3 → ℝ) (offset t : ℝ) : ℝ :=
  normal 0 * γ t 0 + normal 1 * γ t 1 + normal 2 * γ t 2 - offset

theorem analytic_planeEquation (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (normal : Fin 3 → ℝ) (offset : ℝ) :
    AnalyticOnNhd ℝ (planeEquation γ normal offset) univ := by
  intro t _
  exact (((analyticAt_const.mul (hγ 0 t)).add
    (analyticAt_const.mul (hγ 1 t))).add
    (analyticAt_const.mul (hγ 2 t))).sub analyticAt_const

/-- If the analytic source is not contained in a plane, each compact parameter
interval has only finitely many intersections with that plane. -/
theorem finite_plane_section (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (normal : Fin 3 → ℝ) (offset : ℝ)
    (hnot : ∃ z, planeEquation γ normal offset z ≠ 0)
    (K : Set ℝ) (hK : IsCompact K) :
    {t ∈ K | planeEquation γ normal offset t = 0}.Finite := by
  obtain ⟨z, hz⟩ := hnot
  exact analytic_finite_zeros _ (analytic_planeEquation γ hγ normal offset) z hz K hK

def interpolateParameters {n : ℕ} (u v : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  (1 - t) * u i + t * v i

theorem interpolateParameters_zero {n : ℕ} (u v : Fin n → ℝ) :
    interpolateParameters u v 0 = u := by
  funext i
  simp [interpolateParameters]

theorem interpolateParameters_one {n : ℕ} (u v : Fin n → ℝ) :
    interpolateParameters u v 1 = v := by
  funext i
  simp [interpolateParameters]

/-- Convex interpolation preserves strict parameter order. -/
theorem interpolateParameters_strictMono {n : ℕ} (u v : Fin n → ℝ)
    (hu : StrictMono u) (hv : StrictMono v) (t : ℝ) (ht : t ∈ Icc 0 1) :
    StrictMono (interpolateParameters u v t) := by
  intro i j hij
  have h₁ := hu hij
  have h₂ := hv hij
  have h₃ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₁.le)
  have h₄ := mul_nonneg ht.1 (sub_nonneg.mpr h₂.le)
  unfold interpolateParameters
  by_cases hz : t = 0
  · simpa [hz] using h₁
  · have hp : 0 < t * (v j - v i) := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) (sub_pos.mpr h₂)
    nlinarith

/-- The cyclic wrap gap also stays positive for a source with period L. -/
theorem interpolateParameters_span {n : ℕ} (u v : Fin n → ℝ)
    (i j : Fin n) (L : ℝ) (hu : u j - u i < L) (hv : v j - v i < L)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    interpolateParameters u v t j - interpolateParameters u v t i < L := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.le)
  unfold interpolateParameters
  by_cases hz : t = 0
  · simpa [hz] using hu
  · have hp : 0 < t * (L - (v j - v i)) :=
      mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) (sub_pos.mpr hv)
    nlinarith

def scalarTriple (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Signed affine volume for four points on the moving source polygon. -/
def movingVolume {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (u v : Fin n → ℝ)
    (q : Fin 4 → Fin n) (t : ℝ) : ℝ :=
  let p := fun k => γ (interpolateParameters u v t (q k))
  scalarTriple (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)

theorem analytic_movingVolume {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (u v : Fin n → ℝ) (q : Fin 4 → Fin n) :
    AnalyticOnNhd ℝ (movingVolume γ u v q) univ := by
  intro t _
  have hc (k : Fin 4) (i : Fin 3) :
      AnalyticAt ℝ (fun s => γ (interpolateParameters u v s (q k)) i) t := by
    apply (hγ i _).comp
    unfold interpolateParameters
    fun_prop
  have he (k : Fin 4) (i : Fin 3) := (hc k i).sub (hc 0 i)
  exact (((he 1 0).mul (((he 2 1).mul (he 3 2)).sub ((he 2 2).mul (he 3 1)))).sub
    ((he 1 1).mul (((he 2 0).mul (he 3 2)).sub ((he 2 2).mul (he 3 0))))).add
    ((he 1 2).mul (((he 2 0).mul (he 3 1)).sub ((he 2 1).mul (he 3 0))))

/-- For any quadruple generic at the start, its coplanarity determinant vanishes
only finitely often along the explicitly constructed interpolation path. -/
theorem movingVolume_finite_zeros {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (u v : Fin n → ℝ) (q : Fin 4 → Fin n) (hstart : movingVolume γ u v q 0 ≠ 0) :
    {t ∈ Icc (0 : ℝ) 1 | movingVolume γ u v q t = 0}.Finite :=
  analytic_finite_zeros _ (analytic_movingVolume γ hγ u v q) 0 hstart _ isCompact_Icc

def exceptionalTimes {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (u v : Fin n → ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 1 ∧ ∃ q : Fin 4 → Fin n, Function.Injective q ∧ movingVolume γ u v q t = 0}

/-- One finite set contains the events for every quadruple simultaneously. -/
theorem exceptionalTimes_finite {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (u v : Fin n → ℝ)
    (hstart : ∀ q : Fin 4 → Fin n, Function.Injective q → movingVolume γ u v q 0 ≠ 0) :
    (exceptionalTimes γ u v).Finite := by
  classical
  let Q := {q : Fin 4 → Fin n // Function.Injective q}
  have hf : (⋃ q : Q, {t ∈ Icc (0 : ℝ) 1 | movingVolume γ u v q.val t = 0}).Finite :=
    Set.finite_iUnion fun q => movingVolume_finite_zeros γ hγ u v q.val (hstart q.val q.property)
  apply hf.subset
  rintro t ⟨ht, q, hq, hz⟩
  exact mem_iUnion.mpr ⟨⟨q, hq⟩, ht, hz⟩

theorem interpolate_source_continuous {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (u v : Fin n → ℝ) (j : Fin n) :
    Continuous (fun t => γ (interpolateParameters u v t j)) := by
  apply continuous_pi
  intro i
  have hg : Continuous (fun s => γ s i) := continuous_iff_continuousAt.mpr
    (fun t => (hγ i t).continuousAt)
  apply hg.comp
  unfold interpolateParameters
  fun_prop

/-- A concrete continuous path on the exact same analytic source, preserving
ordered parameter lifts and their cyclic wrap gap, with finitely many volume
zeros. This conclusion does not say the zeros are transverse or single. -/
theorem finite_event_interpolation {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (u v : Fin n → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (i j : Fin n) (L : ℝ) (hLu : u j - u i < L) (hLv : v j - v i < L)
    (hstart : ∀ q : Fin 4 → Fin n, Function.Injective q → movingVolume γ u v q 0 ≠ 0) :
    interpolateParameters u v 0 = u ∧ interpolateParameters u v 1 = v ∧
    (∀ t ∈ Icc (0 : ℝ) 1, StrictMono (interpolateParameters u v t) ∧
      interpolateParameters u v t j - interpolateParameters u v t i < L) ∧
    (∀ k, Continuous (fun t => γ (interpolateParameters u v t k))) ∧
    (exceptionalTimes γ u v).Finite :=
  ⟨interpolateParameters_zero u v, interpolateParameters_one u v,
    fun t ht => ⟨interpolateParameters_strictMono u v hu hv t ht,
      interpolateParameters_span u v i j L hLu hLv t ht⟩,
    interpolate_source_continuous γ hγ u v, exceptionalTimes_finite γ hγ u v hstart⟩

end KnotRemanence
