import IntrexagonConeBudget436
import IntrexagonContactOrder436

/-!
# Fixed source windows for the physical contacts

A single finite continuity choice fixes the original source intervals before
any auxiliary chords are selected. These intervals preserve source order and
every strict radial-depth comparison between the original contacts.
-/

namespace Trefoil.Intrexagon
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

private theorem window_mem_ball {i d η s : ℝ} (small : d<η)
    (hs : s∈Icc (i-d) (i+d)) : s∈ball i η := by
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hs.1,hs.2]

/-- A finite set of points admits equal-radius closed windows preserving all
strict source and continuous scalar-value comparisons. -/
theorem finite_continuous_order_windows {S : Set ℝ} (finite : S.Finite)
    (f : ℝ → ℝ) (continuous : Continuous f) {a t : ℝ}
    (source : ∀ i∈S, i∈Ioo a t)
    (values : ∀ i∈S, f i∈Ioo (0:ℝ) 1) :
    ∃ d : ℝ, 0<d ∧
      (∀ i∈S, a < i-d ∧ i+d<t ∧ ∀ s∈Icc (i-d) (i+d), f s∈Ioo (0:ℝ) 1) ∧
      (∀ i∈S, ∀ j∈S, i<j → i+d<j-d) ∧
      (∀ i∈S, ∀ j∈S, f i<f j → ∀ u∈Icc (i-d) (i+d),
        ∀ v∈Icc (j-d) (j+d), f u<f v) := by
  have each (i : ℝ) (hi : i∈S) :
      ∀ᶠ d : ℝ in 𝓝[>] 0,
        a < i-d ∧ i+d<t ∧ ∀ s∈Icc (i-d) (i+d), f s∈Ioo (0:ℝ) 1 := by
    have near : ∀ᶠ s in 𝓝 i, s∈Ioo a t ∧ f s∈Ioo (0:ℝ) 1 := by
      have sourceNear : ∀ᶠ s in 𝓝 i, s∈Ioo a t := isOpen_Ioo.mem_nhds (source i hi)
      exact sourceNear.and
        (continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (values i hi)))
    obtain ⟨η,positive,inside⟩ := Metric.mem_nhds_iff.mp near
    filter_upwards [(eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with d small pos
    have ordered : i-d ≤ i+d := by change 0<d at pos; linarith
    have all (s : ℝ) (hs : s∈Icc (i-d) (i+d)) := inside (window_mem_ball small hs)
    exact ⟨(all _ (left_mem_Icc.mpr ordered)).1.1,
      (all _ (right_mem_Icc.mpr ordered)).1.2,fun s hs => (all s hs).2⟩
  have order (i : ℝ) (_hi : i∈S) (j : ℝ) (_hj : j∈S) :
      ∀ᶠ d : ℝ in 𝓝[>] 0, i<j → i+d<j-d := by
    by_cases ij : i<j
    · have positive : 0<(j-i)/3 := by linarith
      filter_upwards [(eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds] with d small
      intro _
      linarith
    · exact Eventually.of_forall (fun _ h => (ij h).elim)
  have depths (i : ℝ) (_hi : i∈S) (j : ℝ) (_hj : j∈S) :
      ∀ᶠ d : ℝ in 𝓝[>] 0, f i<f j → ∀ u∈Icc (i-d) (i+d),
        ∀ v∈Icc (j-d) (j+d), f u<f v := by
    by_cases ij : f i<f j
    · have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (i,j), f p.1<f p.2 :=
        (continuous.comp continuous_fst).continuousAt.eventually_lt
          (continuous.comp continuous_snd).continuousAt ij
      obtain ⟨η,positive,inside⟩ := Metric.mem_nhds_iff.mp near
      filter_upwards [(eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds] with d small
      intro _ u hu v hv
      have mem : (u,v)∈ball (i,j) η := by
        rw [mem_ball,Prod.dist_eq]
        exact max_lt (window_mem_ball small hu) (window_mem_ball small hv)
      exact inside mem
    · exact Eventually.of_forall (fun _ h => (ij h).elim)
  have allLocal := finite.eventually_all.mpr each
  have allOrder := finite.eventually_all.mpr (fun i hi => finite.eventually_all.mpr (order i hi))
  have allDepth := finite.eventually_all.mpr (fun i hi => finite.eventually_all.mpr (depths i hi))
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d := self_mem_nhdsWithin
  obtain ⟨d,positive,one,two,three⟩ := (pos.and (allLocal.and (allOrder.and allDepth))).exists
  exact ⟨d,positive,one,two,three⟩

/-- The terminal point can move in one fixed neighborhood while remaining
after all contact windows in source order and above them in radial depth. -/
theorem fixed_windows_below_nearby_return {S : Set ℝ} (finite : S.Finite)
    (f : ℝ → ℝ) (continuous : Continuous f) {t : ℝ} {lo hi : ℝ → ℝ}
    (source : ∀ i∈S, hi i<t)
    (depth : ∀ i∈S, ∀ s∈Icc (lo i) (hi i), f s<f t) :
    ∀ᶠ b in 𝓝 t, ∀ i∈S, hi i<b ∧ ∀ s∈Icc (lo i) (hi i), f s<f b := by
  apply finite.eventually_all.mpr
  intro i hit
  have order : ∀ᶠ b in 𝓝 t, hi i<b := eventually_gt_nhds (source i hit)
  have below : ∀ᶠ b in 𝓝 t, ∀ s∈Icc (lo i) (hi i), f s<f b := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact (continuous.comp continuous_snd).continuousAt.eventually_lt
      (continuous.comp continuous_fst).continuousAt (depth i hit s hs)
  exact order.and below

end
end Trefoil.Intrexagon
