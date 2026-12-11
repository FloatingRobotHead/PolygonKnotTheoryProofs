module

public import KnotRemanence.EventsOutsideBad

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

def stepVolume {m n : ℕ} (γ : ℝ → Fin 3 → ℝ) (left right : Fin m)
    (j : Fin n) (anchors : (Fin m × Fin n) → ℝ) (q : Fin 4 → Fin n) (t : ℝ) : ℝ :=
  configurationVolume γ q (coordinateStep left right j anchors t)

theorem analytic_coordinateStep {m n : ℕ} (left right : Fin m) (j : Fin n)
    (anchors : (Fin m × Fin n) → ℝ) (t : ℝ) :
    AnalyticAt ℝ (coordinateStep left right j anchors) t := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases h : i = j
  · subst i
    simp only [coordinateStep, Function.update_self]
    fun_prop
  · simp only [coordinateStep, Function.update_of_ne h]
    exact analyticAt_const

theorem analytic_stepVolume {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (j : Fin n) (anchors : (Fin m × Fin n) → ℝ) (q : Fin 4 → Fin n) :
    AnalyticOnNhd ℝ (stepVolume γ left right j anchors q) univ := by
  intro t _
  exact (analytic_configurationVolume γ hγ q _ (mem_univ _)).comp
    (f := coordinateStep left right j anchors) (analytic_coordinateStep left right j anchors t)

def stepExceptionalTimes {m n : ℕ} (γ : ℝ → Fin 3 → ℝ) (left right : Fin m)
    (j : Fin n) (anchors : (Fin m × Fin n) → ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 1 ∧ coordinateStep left right j anchors t ∈ coplanarityWalls γ n}

theorem stepExceptionalTimes_finite {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (j : Fin n) (anchors : (Fin m × Fin n) → ℝ)
    (hstart : corner left right j.val anchors ∉ coplanarityWalls γ n) :
    (stepExceptionalTimes γ left right j anchors).Finite := by
  have hf (q : QuadrupleIndex n) :
      {t ∈ Icc (0 : ℝ) 1 | stepVolume γ left right j anchors q.val t = 0}.Finite := by
    apply analytic_finite_zeros _ (analytic_stepVolume γ hγ left right j anchors q.val) 0
      _ _ isCompact_Icc
    intro hz
    apply hstart
    refine ⟨q.val, q.property, ?_⟩
    simpa only [stepVolume, coordinateStep_start] using hz
  apply (Set.finite_iUnion hf).subset
  rintro t ⟨ht, q, hq, hz⟩
  exact mem_iUnion.mpr ⟨⟨q, hq⟩, ht, hz⟩

theorem configurationVolume_update_of_not_mem {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (j : Fin n) (hj : j ∉ range q) (u : Fin n → ℝ) (t : ℝ) :
    configurationVolume γ q (Function.update u j t) = configurationVolume γ q u := by
  have hq (k : Fin 4) : q k ≠ j := by
    intro h
    exact hj ⟨k, h⟩
  simp [configurationVolume, Function.update_of_ne (hq _)]

theorem stepVolume_hasDerivAt {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (j : Fin n) (anchors : (Fin m × Fin n) → ℝ) (q : Fin 4 → Fin n) (t : ℝ) :
    HasDerivAt (stepVolume γ left right j anchors q)
      (coordinateVolumeDerivative γ q j (coordinateStep left right j anchors t) *
        (anchors (right, j) - anchors (left, j))) t := by
  have hl : HasDerivAt (fun s : ℝ => (1-s) * anchors (left, j) + s * anchors (right, j))
      (anchors (right, j) - anchors (left, j)) t := by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
      (anchors (left, j))).add ((hasDerivAt_id t).mul_const (anchors (right, j))) using 1
    · funext s
      dsimp
    · ring
  exact (coordinateVolumeDerivative_hasDerivAt γ hγ q j (corner left right j.val anchors)
    ((1-t)*anchors (left,j)+t*anchors (right,j))).comp t hl

/-- Every event of a bad-set-avoiding coordinate step has a nonzero actual time
derivative. The moving vertex participates, and a stationary step has no events. -/
theorem stepVolume_event_derivative_ne_zero {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (left right : Fin m) (j : Fin n) (anchors : (Fin m × Fin n) → ℝ)
    (hstart : corner left right j.val anchors ∉ coplanarityWalls γ n)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (t : ℝ)
    (hb : coordinateStep left right j anchors t ∉ badConfigurations γ n)
    (hz : stepVolume γ left right j anchors q t = 0) :
    coordinateVolumeDerivative γ q j (coordinateStep left right j anchors t) *
      (anchors (right, j) - anchors (left, j)) ≠ 0 := by
  have hj : j ∈ range q := by
    by_contra h
    apply hstart
    refine ⟨q, hq, ?_⟩
    simpa only [stepVolume, coordinateStep, configurationVolume_update_of_not_mem γ q j h] using hz
  have hm : anchors (right, j) - anchors (left, j) ≠ 0 := by
    intro h
    have he : anchors (right, j) = anchors (left, j) := sub_eq_zero.mp h
    have hs : coordinateStep left right j anchors t = corner left right j.val anchors := by
      have ha : (1-t)*anchors (left,j)+t*anchors (right,j) = anchors (left,j) := by rw [he]; ring
      have hc : corner left right j.val anchors j = anchors (left,j) := by
        simp [corner, coordinateProjection, cornerEmbedding]
      unfold coordinateStep
      rw [ha, ← hc, Function.update_eq_self]
    exact hstart ⟨q, hq, by simpa only [stepVolume, hs] using hz⟩
  exact mul_ne_zero (off_bad_coordinate_derivative_ne_zero γ _ hb q hq j hj hz) hm

/-- A finite family of coordinate steps has finitely many exceptional step-time
pairs. At each pair exactly one geometric wall vanishes, with a nonzero time
derivative. No transversality assumption is added beyond avoiding the actual
bad set. -/
theorem staircase_finite_ordinary_events {m n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (left right : Fin m)
    (anchors : (Fin m × Fin n) → ℝ)
    (hc : ∀ j : Fin n, corner left right j.val anchors ∉ coplanarityWalls γ n)
    (hb : ∀ (j : Fin n) t, t ∈ Icc (0 : ℝ) 1 →
      coordinateStep left right j anchors t ∉ badConfigurations γ n) :
    {p : Fin n × ℝ | p.2 ∈ stepExceptionalTimes γ left right p.1 anchors}.Finite ∧
    ∀ (j : Fin n) t, t ∈ stepExceptionalTimes γ left right j anchors →
      ∃ q : Fin 4 → Fin n, Function.Injective q ∧ stepVolume γ left right j anchors q t = 0 ∧
        (∀ r : Fin 4 → Fin n, Function.Injective r →
          stepVolume γ left right j anchors r t = 0 → range r = range q) ∧
        ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (stepVolume γ left right j anchors q) a t := by
  constructor
  · have hf := Set.finite_iUnion (fun j : Fin n =>
      (stepExceptionalTimes_finite γ hγ left right j anchors (hc j)).image (fun t => (j,t)))
    apply hf.subset
    rintro ⟨j,t⟩ ht
    exact mem_iUnion.mpr ⟨j, t, ht, rfl⟩
  · rintro j t ⟨ht, q, hq, hz⟩
    refine ⟨q, hq, hz, ?_, _, ?_, stepVolume_hasDerivAt γ hγ left right j anchors q t⟩
    · intro r hr hzr
      exact off_bad_unique_geometric_wall γ _ (hb j t ht) r q hr hq hzr hz
    · exact stepVolume_event_derivative_ne_zero γ left right j anchors (hc j) q hq t (hb j t ht) hz

end
end KnotRemanence
