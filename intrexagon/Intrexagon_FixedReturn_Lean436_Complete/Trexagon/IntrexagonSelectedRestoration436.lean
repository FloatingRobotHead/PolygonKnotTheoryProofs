import IntrexagonAssembleRestoration436
import IntrexagonUnavailableRestoration436
import IntrexagonPreparedEvent436
import IntrexagonConeBudget436

/-!
# Selecting and restoring the unavailable spectators

At a fixed prepared event, retain only the earlier intervals whose projected
original-arc hull contains the return direction. Restore every later cut and
every other earlier cut. The finite remaining spectator union is compact, so
the preselected cone-clearance scale gives the required separating sphere.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle _root_.Trefoil.Intrexagon
open scoped Topology
noncomputable section

/-- Membership in the projected hull of one fixed original source interval. -/
def intervalHullAvailable (K : AnalyticKnot) (ρ : Space →L[ℝ] ℝ)
    (P : Space →L[ℝ] ℂ) (a b l r : ℝ) : Prop :=
  (ρ (K.curve b-K.curve a))⁻¹ • P (K.curve b-K.curve a) ∈
    interior (convexHull ℝ
      ((fun s => (ρ (K.curve s-K.curve a))⁻¹ • P (K.curve s-K.curve a)) '' Icc l r))

/-- Precisely the earlier available intervals remain as spectator chords. -/
def availableEarlier {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) (ρ : Space →L[ℝ] ℝ)
    (P : Space →L[ℝ] ℂ) (lo hi : ℝ → ℝ) : Finset ℝ := by
  classical
  exact (E.D.earlierSites C.i).filter
    (fun j => intervalHullAvailable K ρ P E.a E.b (lo j) (hi j))

/-- The finite restoration set is determined by availability. No motion or
trace inclusion is assumed: they are constructed from the private graph data. -/
theorem restore_selected_unavailable
    {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (nonplanar : ¬LiesInPlane K) (ordered : SourceOrderedPrivateCuts E.D)
    (graphs : SourceCutGraphs E.D)
    (planes : ∀ j∈E.D.sites, ∃ G : GoodCut K,
      G.normal (K.curve E.a)=G.level ∧
      G.normal (K.curve (E.D.cut j).1)=G.level ∧
      G.normal (K.curve (E.D.cut j).2)=G.level)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Surjective (fun x => (ρ x,P x)))
    (lo hi : ℝ → ℝ)
    (windows : ∀ j∈E.D.sites, Icc (E.D.cut j).1 (E.D.cut j).2 ⊆ Ioo (lo j) (hi j))
    (positiveReturn : 0<ρ (K.curve E.b-K.curve E.a))
    (positive : ∀ j∈E.D.sites, ∀ s∈Icc (lo j) (hi j), 0<ρ (K.curve s-K.curve E.a)) :
    Nonempty (RestoredChordTraces C
      (⋃ j∈availableEarlier C ρ P lo hi, cutEdge K (E.D.cut j))) := by
  classical
  let kept := availableEarlier C ρ P lo hi
  let F := E.D.sites.erase C.i \ kept
  have keptEarlier {j : ℝ} (hj : j∈kept) : j∈E.D.earlierSites C.i :=
    (Finset.mem_filter.mp hj).1
  have subset : F ⊆ E.D.sites := fun _ hj =>
    Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hj).1
  have focus : C.i∉F := by simp [F]
  have allLater : E.D.laterSites C.i ⊆ F := by
    intro j hj
    obtain ⟨site,after⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_erase.mpr ⟨after.ne',site⟩,?_⟩
    intro hk
    exact (Finset.mem_filter.mp (keptEarlier hk)).2.asymm after
  have remaining : E.D.earlierSites C.i \ F=kept := by
    ext j
    constructor
    · intro h
      obtain ⟨earlier,notF⟩ := Finset.mem_sdiff.mp h
      by_contra notKept
      obtain ⟨site,before⟩ := Finset.mem_filter.mp earlier
      exact notF (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨before.ne,site⟩,notKept⟩)
    · intro h
      refine Finset.mem_sdiff.mpr ⟨keptEarlier h,?_⟩
      intro hF
      exact (Finset.mem_sdiff.mp hF).2 h
  obtain ⟨hv,hw,_,_,_,_⟩ := C.central_fraction_bounds
  have Lb : E.L<E.b := E.times.2.1.trans E.times.2.2.1
  have bR : E.b<E.R := E.times.2.2.2.1.trans E.times.2.2.2.2.1
  have event : E.b∈secantEvents K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.L E.R :=
    ⟨⟨Lb.le,bR.le⟩,C.v,hv,C.w,hw,C.crossing⟩
  have regular := E.D.originalRegularAtEvents C.i C.site E.b event
  have restorable (j : ℝ) (hj : j∈F) :
      ∃ g : GraphCutData K E.a E.R j (E.D.room j) (E.D.cut j),
      Disjoint (Cap.graphChordTrack K.curve g.height (E.D.cut j).1 (E.D.cut j).2)
        (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1) := by
    have site := subset hj
    obtain ⟨g⟩ := graphs j site
    refine ⟨g,?_⟩
    by_cases before : j<C.i
    · have out : ¬intervalHullAvailable K ρ P E.a E.b (lo j) (hi j) := by
        intro inside
        exact (Finset.mem_sdiff.mp hj).2
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨site,before⟩,inside⟩)
      obtain ⟨G,ga,gl,gr⟩ := planes j site
      have order := E.D.order j site
      have lr := order.2.1.trans order.2.2.1
      exact unavailable_interval_graph_track_clear K nonplanar ρ P chart g G
        order.1 lr (order.2.2.2.trans Lb) (bR.trans E.times.2.2.2.2.2)
        (windows j site (left_mem_Icc.mpr lr.le))
        (windows j site (right_mem_Icc.mpr lr.le))
        ga gl gr positiveReturn (positive j site) out regular
    · have ji : j≠C.i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
      have after : C.i<j := lt_of_le_of_ne (le_of_not_gt before) (Ne.symm ji)
      exact later_interval_graph_track_clear C ordered (Finset.mem_filter.mpr ⟨site,after⟩) g
  have result := assemble_restored_chord_traces C F subset focus allLater restorable
  simpa only [remaining] using result

/-- A finite union of original endpoint chords is compact. -/
theorem compact_spectator_union {K : AnalyticKnot} {a L R : ℝ}
    (D : ResolvedSweep K a L R) (J : Finset ℝ) :
    IsCompact (⋃ j∈J, cutEdge K (D.cut j)) :=
  J.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc.image (by unfold edge; fun_prop))

/-- Room clearance supplies exactly the finite spectator-union condition of
the restored-source separating-sphere theorem. -/
theorem hexagon_of_restored_chord_rooms
    {K : AnalyticKnot} (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow)
    (J : Finset ℝ) (subset : J ⊆ E.D.sites)
    (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (room : C.box E.b '' cylinder ⊆ E.D.room C.i)
    {G : GoodCut K} (cut : OriginalArcCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G)
    (clear : ∀ j∈J, Disjoint (AlignedCut.sweep (K.curve E.b)
      (originalArc K (E.D.cut C.i).2 E.b ∪
        triangleDisk C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2))) (E.D.room j))
    (restore : RestoredChordTraces C (⋃ j∈J, cutEdge K (E.D.cut j))) :
    HasTrefoilHexagon K := by
  apply hexagon_of_restored_source_traces E C fan aff room cut (compact_spectator_union E.D J) ?_ restore
  apply Set.disjoint_left.mpr
  intro x hx hit
  obtain ⟨j,hj,chord⟩ := mem_iUnion₂.mp hit
  exact Set.disjoint_left.mp (clear j hj) hx (E.D.localEdge j (subset hj) chord)

/-- One scale chosen before the cuts handles every restored event whose
remaining earlier spectators precede all physical contacts of the late arc. -/
theorem uniform_scale_for_restored_trace_hexagon
    (K : AnalyticKnot) {a t : ℝ} (exposed : Exposed K a) (short : t<a+1) :
    ∃ ε>0, ∀ (h : ℝ) (E : Event K), LocalizedLoss K a t h ε E →
      ∀ (C : MarkedCrossingChart E.toCrossingWindow) (J : Finset ℝ),
      J ⊆ E.D.earlierSites C.i →
      (∀ j∈J, BeforeLateContacts K a t j C.i) →
      ∀ (_fan : Slide.SourceFan K E.a E.b),
      (∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v) →
      C.box E.b '' cylinder ⊆ E.D.room C.i →
      ∀ (G : GoodCut K), OriginalArcCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G →
      RestoredChordTraces C (⋃ j∈J, cutEdge K (E.D.cut j)) → HasTrefoilHexagon K := by
  obtain ⟨ε,positive,clear⟩ := common_late_cone_clearance K exposed short
  refine ⟨ε,positive,?_⟩
  intro h E loc C J earlier station fan aff room G cut restore
  have subset : J ⊆ E.D.sites := fun _ hj => (Finset.mem_filter.mp (earlier hj)).1
  apply hexagon_of_restored_chord_rooms E C J subset fan aff room cut ?_ restore
  intro j hj
  have physicalJ := (loc.sites j).mp (subset hj)
  have physicalI := (loc.sites C.i).mp C.site
  obtain ⟨hv,_,_,_,_,_⟩ := C.central_fraction_bounds
  exact clear h E.toCrossingWindow loc j physicalJ C.i physicalI (station j hj)
    C.site C.crossingPoint ⟨C.v,Ioo_subset_Icc_self hv,rfl⟩


/-- The two station inequalities supplied by changing the return give the
exact physical-contact order needed by the late original-arc cone. -/
theorem before_late_contacts_of_station_order
    (K : AnalyticKnot) {a t i j : ℝ} (short : t<a+1)
    (x : ℝ → ℝ)
    (positions : ∀ p∈physicalSites K a t, x p∈Ioo (0:ℝ) 1 ∧
      K.curve p=edge (K.curve a) (K.curve t) (x p))
    (hi : i∈physicalSites K a t) (hj : j∈physicalSites K a t)
    (first : x i<x j)
    (later : ∀ k∈physicalSites K a t, j<k → x i<x k) :
    BeforeLateContacts K a t i j := by
  have aBeforeT : a<t := hj.1.1.trans hj.1.2
  have distinct := curve_distinct_short K aBeforeT short
  have injective : Function.Injective (edge (K.curve a) (K.curve t)) := by
    intro u v eq
    have zero : (u-v) • (K.curve t-K.curve a)=0 := by
      calc
        _ = edge (K.curve a) (K.curve t) u-edge (K.curve a) (K.curve t) v := by
          unfold edge
          module
        _ = 0 := by rw [eq,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr distinct))
  refine ⟨x i,(positions i hi).1,(positions i hi).2,?_⟩
  intro s hs z hz hit
  have beforeTerminal : s<t := by
    apply lt_of_le_of_ne hs.2
    intro eq
    subst s
    have z1 : z=1 := injective (by simpa [edge] using hit.symm)
    exact hz.2.ne z1
  have physical : s∈physicalSites K a t :=
    ⟨⟨hj.1.1.trans_le hs.1,beforeTerminal⟩,z,hz,hit⟩
  have station : z=x s := injective (hit.symm.trans (positions s physical).2)
  rw [station]
  rcases hs.1.eq_or_lt with same|after
  · simpa only [←same] using first
  · exact later s physical after

end
end Trefoil.OneHole.Extraction
