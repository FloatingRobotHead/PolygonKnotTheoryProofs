module

public import KnotRemanence.DimensionProjection
public import KnotRemanence.GenericPolygons
public import KnotRemanence.PlaneSections
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Actual collinearity, double-coplanarity and critical-coplanarity sets.
They are closed, so compact localization is available. Their Hausdorff dimension
bound is not proved in this module and stays explicit in the path theorem. -/

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

abbrev QuadrupleIndex (n : ℕ) := {q : Fin 4 → Fin n // Function.Injective q}

/-- Distinct geometric walls, rather than different orderings of the same four
indices. This prevents the permutation copies from counting as double events. -/
abbrev DistinctWallPair (n : ℕ) :=
  {p : QuadrupleIndex n × QuadrupleIndex n // range p.1.val ≠ range p.2.val}

def tripleNormal {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (q : Fin 3 → Fin n) (u : Fin n → ℝ) :
    Fin 3 → ℝ := crossProduct (γ (u (q 1)) - γ (u (q 0))) (γ (u (q 2)) - γ (u (q 0)))

def coordinateVolumeDerivative {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (j : Fin n) (u : Fin n → ℝ) : ℝ :=
  fderiv ℝ (configurationVolume γ q) u (Pi.single j 1)

def collinearConfigurations (γ : ℝ → Fin 3 → ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  ⋃ q : {q : Fin 3 → Fin n // Function.Injective q}, {u | tripleNormal γ q.val u = 0}

def doubleConfigurations (γ : ℝ → Fin 3 → ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  ⋃ p : DistinctWallPair n,
    {u | configurationVolume γ p.val.1.val u = 0 ∧ configurationVolume γ p.val.2.val u = 0}

def criticalConfigurations (γ : ℝ → Fin 3 → ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  ⋃ q : QuadrupleIndex n, ⋃ j : {j : Fin n // j ∈ range q.val},
    {u | configurationVolume γ q.val u = 0 ∧ coordinateVolumeDerivative γ q.val j.val u = 0}

def badConfigurations (γ : ℝ → Fin 3 → ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  (collinearConfigurations γ n ∪ doubleConfigurations γ n) ∪ criticalConfigurations γ n

def localizedBadConfigurations {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (K : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) := K ∩ badConfigurations γ n

theorem continuous_configurationVolume {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (q : Fin 4 → Fin n) :
    Continuous (configurationVolume γ q) :=
  continuous_iff_continuousAt.mpr (fun u =>
    ((analytic_configurationVolume γ hγ q) u (mem_univ u)).continuousAt)

theorem continuous_tripleNormal {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (q : Fin 3 → Fin n) :
    Continuous (tripleNormal γ q) := by
  have hc (k : Fin 3) (i : Fin 3) : Continuous (fun u : Fin n → ℝ => γ (u (q k)) i) :=
    (continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt)).comp (continuous_apply (q k))
  have he (k : Fin 3) (i : Fin 3) := (hc k i).sub (hc 0 i)
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((he 1 1).mul (he 2 2)).sub ((he 1 2).mul (he 2 1))
  · exact ((he 1 2).mul (he 2 0)).sub ((he 1 0).mul (he 2 2))
  · exact ((he 1 0).mul (he 2 1)).sub ((he 1 1).mul (he 2 0))

theorem continuous_coordinateVolumeDerivative {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (q : Fin 4 → Fin n) (j : Fin n) :
    Continuous (coordinateVolumeDerivative γ q j) := by
  have hc : ContDiff ℝ 1 (configurationVolume γ q) := (analytic_configurationVolume γ hγ q).contDiff
  exact (hc.continuous_fderiv_apply (by decide)).comp (continuous_id.prodMk continuous_const)

theorem collinearConfigurations_closed (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (n : ℕ) :
    IsClosed (collinearConfigurations γ n) :=
  isClosed_iUnion_of_finite (fun q => isClosed_eq (continuous_tripleNormal γ hγ q.val) continuous_const)

theorem doubleConfigurations_closed (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (n : ℕ) :
    IsClosed (doubleConfigurations γ n) :=
  isClosed_iUnion_of_finite (fun p =>
    (isClosed_eq (continuous_configurationVolume γ hγ p.val.1.val) continuous_const).inter
      (isClosed_eq (continuous_configurationVolume γ hγ p.val.2.val) continuous_const))

theorem criticalConfigurations_closed (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (n : ℕ) :
    IsClosed (criticalConfigurations γ n) :=
  isClosed_iUnion_of_finite (fun q => isClosed_iUnion_of_finite (fun j =>
    (isClosed_eq (continuous_configurationVolume γ hγ q.val) continuous_const).inter
      (isClosed_eq (continuous_coordinateVolumeDerivative γ hγ q.val j.val) continuous_const)))

theorem badConfigurations_closed (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (n : ℕ) :
    IsClosed (badConfigurations γ n) :=
  ((collinearConfigurations_closed γ hγ n).union (doubleConfigurations_closed γ hγ n)).union
    (criticalConfigurations_closed γ hγ n)

theorem localizedBadConfigurations_compact {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (K : Set (Fin n → ℝ)) (hK : IsCompact K) :
    IsCompact (localizedBadConfigurations γ K) := hK.inter_right (badConfigurations_closed γ hγ n)

theorem badConfigurations_subset_walls {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (hn : 4 ≤ n) :
    badConfigurations γ n ⊆ coplanarityWalls γ n := by
  intro u hu
  rcases hu with (ht | hd) | hc
  · obtain ⟨q, hq⟩ := mem_iUnion.mp ht
    by_contra hnot
    have hg := vertexGeneralPosition_of_off_walls γ u hn hnot
    have hi : AffineIndependent ℝ ![γ (u (q.val 0)), γ (u (q.val 1)), γ (u (q.val 2))] := by
      convert hg.triples q.val q.property using 1
      funext k
      fin_cases k <;> rfl
    exact independent_triple_normal_ne_zero _ _ _ hi hq
  · obtain ⟨p, hp⟩ := mem_iUnion.mp hd
    exact ⟨p.val.1.val, p.val.1.property, hp.1⟩
  · obtain ⟨q, hq⟩ := mem_iUnion.mp hc
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    exact ⟨q.val, q.property, hj.1⟩

/-- For the actual closed bad loci, compactness and the projection step are
proved. Only the Hausdorff bound is left as a geometric size assumption here.
The paths avoid every bad configuration whenever they lie in the region K. -/
theorem actual_bad_avoidance_of_dimension {E : Type*} [Fintype E] {m n : ℕ}
    (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (left right : E → Fin m)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hd : dimH (localizedBadConfigurations γ K) ≤ (n - 2 : ℕ))
    (U : Set ((Fin m × Fin n) → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ anchors ∈ U,
      (∀ e (k : Fin (n + 1)), corner (left e) (right e) k.val anchors ∉ coplanarityWalls γ n) ∧
      (∀ e t, staircasePath (left e) (right e) anchors t ∈ K →
        staircasePath (left e) (right e) anchors t ∉ badConfigurations γ n) := by
  obtain ⟨anchors, ha, hc, hp⟩ := nonplanar_staircase_paths_of_dimension (by omega)
    γ hγ hplane left right (localizedBadConfigurations γ K)
    (localizedBadConfigurations_compact γ hγ K hK) hd
    (fun _ h => badConfigurations_subset_walls γ hn h.2) U hU hne
  exact ⟨anchors, ha, hc, fun e t ht hb => hp e t ⟨ht, hb⟩⟩

/-- A whole-path version on one parameter box. The allowed anchor set enforces
box membership, so there is no residual assumption that a path stays in K. -/
theorem actual_bad_avoidance_in_box_of_dimension {E : Type*} [Fintype E] {m n : ℕ}
    (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (left right : E → Fin m) (lo hi : Fin n → ℝ)
    (hd : dimH (localizedBadConfigurations γ (Icc lo hi)) ≤ (n - 2 : ℕ))
    (U : Set ((Fin m × Fin n) → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hbox : ∀ anchors ∈ U, ∀ a, InParameterBox lo hi (fun i => anchors (a, i))) :
    ∃ anchors ∈ U,
      (∀ e (k : Fin (n + 1)), corner (left e) (right e) k.val anchors ∉ coplanarityWalls γ n) ∧
      (∀ e t, InParameterBox lo hi (staircasePath (left e) (right e) anchors t) ∧
        staircasePath (left e) (right e) anchors t ∉ badConfigurations γ n) := by
  obtain ⟨anchors, ha, hc, hp⟩ := actual_bad_avoidance_of_dimension hn γ hγ hplane left right
    (Icc lo hi) isCompact_Icc hd U hU hne
  refine ⟨anchors, ha, hc, ?_⟩
  intro e t
  have hb := staircasePath_stays_in_box (left e) (right e) anchors lo hi
    (hbox anchors ha (left e)) (hbox anchors ha (right e)) t
  exact ⟨hb, hp e t ⟨fun i => (hb i).1.le, fun i => (hb i).2.le⟩⟩

end
end KnotRemanence
