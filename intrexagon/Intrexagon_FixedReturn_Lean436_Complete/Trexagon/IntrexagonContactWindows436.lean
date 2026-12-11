import IntrexagonConeBudget436
import IntrexagonContactOrder436
import IntrexagonRadialChart436
import IntrexagonOriginalArcCone436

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
open private finite_physicalSites from PhysicalEventApproximation
open private independent_three from GoodPlaneExtraction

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

/-- In a normalized linear chart, a physical contact's depth is precisely
its proper affine station on the original return. -/
theorem physical_station_in_chart {K : AnalyticKnot} {a t : ℝ}
    (ρ : Space →L[ℝ] ℝ) (normalized : ρ (K.curve t-K.curve a)=1)
    {i : ℝ} (site : i∈physicalSites K a t) :
    ρ (K.curve i-K.curve a)∈Ioo (0:ℝ) 1 ∧
      K.curve i=edge (K.curve a) (K.curve t) (ρ (K.curve i-K.curve a)) := by
  obtain ⟨_,x,hx,hit⟩ := site
  have centered : K.curve i-K.curve a=x • (K.curve t-K.curve a) := by
    rw [hit]
    unfold edge
    module
  have depth : ρ (K.curve i-K.curve a)=x := by
    rw [centered,map_smul,normalized]
    simp
  exact ⟨depth ▸ hx,by rw [depth]; exact hit⟩

/-- These are fixed original source intervals, with a terminal neighborhood
chosen before any edited crossing or auxiliary chord. -/
structure ContactWindows (K : AnalyticKnot) (a t : ℝ) where
  depth : Space →L[ℝ] ℝ
  screen : Space →L[ℝ] ℂ
  chart : Function.Bijective (fun x => (depth x,screen x))
  normalized : depth (K.curve t-K.curve a)=1
  radius : ℝ
  positiveRadius : 0<radius
  bounds : ∀ i∈physicalSites K a t, a < i-radius ∧ i+radius<t
  sourceOrder : ∀ i∈physicalSites K a t, ∀ j∈physicalSites K a t,
    i<j → i+radius<j-radius
  positive : ∀ i∈physicalSites K a t, ∀ s∈Icc (i-radius) (i+radius),
    0<depth (K.curve s-K.curve a)
  depthOrder : ∀ i∈physicalSites K a t, ∀ j∈physicalSites K a t,
    depth (K.curve i-K.curve a)<depth (K.curve j-K.curve a) →
    ∀ u∈Icc (i-radius) (i+radius), ∀ v∈Icc (j-radius) (j+radius),
      depth (K.curve u-K.curve a)<depth (K.curve v-K.curve a)
  terminalRadius : ℝ
  positiveTerminalRadius : 0<terminalRadius
  nearReturn : ∀ b : ℝ, |b-t|<terminalRadius →
    b∈Ioo a (a+1) ∧ 0<depth (K.curve b-K.curve a) ∧
      ∀ i∈physicalSites K a t, i+radius<b ∧
        ∀ s∈Icc (i-radius) (i+radius), depth (K.curve s-K.curve a)<depth (K.curve b-K.curve a)

/-- Every physical return has fixed contact windows preserving all pairwise
station comparisons, uniformly for all sufficiently nearby terminal points. -/
theorem contact_windows_exist (K : AnalyticKnot) {a t : ℝ} (turn : t∈Ioo a (a+1)) :
    Nonempty (ContactWindows K a t) := by
  have nonzero : K.curve t-K.curve a≠0 :=
    sub_ne_zero.mpr (curve_distinct_short K turn.1 turn.2)
  obtain ⟨ρ,P,chart,normalized⟩ := normalized_radial_chart _ nonzero
  let f (s : ℝ) := ρ (K.curve s-K.curve a)
  have continuous : Continuous f := by
    have ck := (K.analytic.contDiff (n:=1)).continuous
    dsimp [f]
    fun_prop
  have fin : (physicalSites K a t).Finite := finite_physicalSites K a t
  obtain ⟨d,dp,localBounds,ordered,depths⟩ := finite_continuous_order_windows fin f continuous
    (fun i hi => hi.1) (fun i hi => (physical_station_in_chart ρ normalized hi).1)
  have below := fixed_windows_below_nearby_return fin f continuous
    (lo:=fun i => i-d) (hi:=fun i => i+d)
    (fun i hi => (localBounds i hi).2.1)
    (fun i hi s hs => by
      change f s<ρ (K.curve t-K.curve a)
      rw [normalized]
      exact ((localBounds i hi).2.2 s hs).2)
  have positive : ∀ᶠ b in 𝓝 t, 0<f b := continuous.continuousAt.eventually_const_lt
    (by change 0<ρ (K.curve t-K.curve a); rw [normalized]; exact zero_lt_one)
  have source : ∀ᶠ b in 𝓝 t, b∈Ioo a (a+1) := isOpen_Ioo.mem_nhds turn
  obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp (source.and (positive.and below))
  refine ⟨⟨ρ,P,chart,normalized,d,dp,
    fun i hi => ⟨(localBounds i hi).1,(localBounds i hi).2.1⟩,
    ordered,fun i hi s hs => ((localBounds i hi).2.2 s hs).1,depths,ε,ep,?_⟩⟩
  intro b hb
  exact inside (by rwa [mem_ball,Real.dist_eq])

/-- Goodness makes the active original endpoint chord transverse at every
original point of its cutting plane, including both chord endpoints. -/
theorem _root_.Trefoil.OneHole.Extraction.OriginalArcCut.endpoint_frame
    {K : AnalyticKnot} {a l r b s : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) (onPlane : G.normal (K.curve s)=G.level) :
    LinearIndependent ℝ ![K.curve b-K.curve a,K.curve r-K.curve l,deriv K.curve s] := by
  have directions : LinearIndependent ℝ ![K.curve b-K.curve a,K.curve r-K.curve l] := by
    apply Fintype.linearIndependent_iff.mpr
    intro k eq i
    have kill := Fintype.linearIndependent_iff.mp cut.transverse ![0,k 1,k 0]
      (by simpa [Fin.sum_univ_three,Fin.sum_univ_two,add_comm] using eq)
    fin_cases i
    · exact kill 2
    · exact kill 1
  have first := independent_three (G.transverse s onPlane)
    (by rw [map_sub,cut.hits.2.2.2,cut.hits.1,sub_self])
    (by rw [map_sub,cut.hits.2.2.1,cut.hits.2.1,sub_self]) directions
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have kill := Fintype.linearIndependent_iff.mp first ![k 2,k 0,k 1]
    (by simpa [Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using eq)
  fin_cases i
  · exact kill 1
  · exact kill 2
  · exact kill 0

/-- The active good-plane cut is available in any fixed source interval
strictly containing its two original endpoints. -/
theorem _root_.Trefoil.OneHole.Extraction.OriginalArcCut.available
    {K : AnalyticKnot} {a l r b c d : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) (hl : l∈Ioo c d) (hr : r∈Ioo c d) :
    _root_.Intrexagon.ContactOrder.Available K (K.curve a) (K.curve b) c d := by
  obtain ⟨v,hv,w,hw,hit⟩ := cut.crosses
  exact ⟨l,hl,r,hr,cut.order.2.1,v,hv,w,hw,hit,
    cut.endpoint_frame cut.hits.2.1,cut.endpoint_frame cut.hits.2.2.1⟩

end
end Trefoil.Intrexagon
