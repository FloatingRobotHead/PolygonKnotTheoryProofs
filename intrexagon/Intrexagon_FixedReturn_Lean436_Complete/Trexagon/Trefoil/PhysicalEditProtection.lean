import TrexagonCompat
import Trefoil.SpectatorRoomChoice
import Trefoil.CommonMovingSmoothing

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle PhysicalWall
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i ε : ℝ} {E : Event K}

structure RestrictedRooms (E : Event K) (i : ℝ) where
  room : ℝ → Set Space
  opened : ∀ j, IsOpen (room j)
  subset : ∀ j, room j ⊆ E.D.room j
  active : room i = E.D.room i
  arc : ∀ j∈E.D.sites, cutArc K (E.D.cut j) ⊆ room j
  edge : ∀ j∈E.D.sites, cutEdge K (E.D.cut j) ⊆ room j

noncomputable def RestrictedRooms.event (W : RestrictedRooms E i) : Event K :=
  changeEventRooms E W.room W.opened
    (fun j hj k hk ne => (E.D.apart hj hk ne).mono (W.subset j) (W.subset k)) W.arc W.edge

theorem RestrictedRooms.localized (W : RestrictedRooms E i) (loc : LocalizedLoss K a t i ε E) :
    LocalizedLoss K a t i ε W.event :=
  ⟨loc.anchor,loc.bracket,loc.regular,loc.before,loc.after,fun j => (W.subset j).trans (loc.support j),
    loc.sites,loc.active⟩

noncomputable def RestrictedRooms.chart (W : RestrictedRooms E i) (C : MarkedCrossingChart E.toCrossingWindow)
    (label : C.i=i) : MarkedCrossingChart W.event.toCrossingWindow :=
  { C with
    cylinder_in_room := by
      change ∀ᶠ s in 𝓝 E.b, ∀ z : Time, ∀ y : ℂ, ‖y‖≤1 → C.box s (z.val,y)∈W.room C.i
      simpa only [label,W.active] using! C.cylinder_in_room}

theorem RestrictedRooms.same_knots (W : RestrictedRooms E i) :
    W.event.D.family=E.D.family ∧ W.event.p=E.p ∧ W.event.b=E.b ∧ W.event.q=E.q :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem restricted_rooms_clear_iff {S : Set Space} (closed : IsClosed S) :
    (∃ W : RestrictedRooms E i, Disjoint S (spectatorProtection W.event i)) ↔
      ∀ j∈E.D.sites, j≠i → Disjoint S (cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j)) := by
  classical
  constructor
  · rintro ⟨W,clear⟩ j hj ne
    exact clear.mono_right ((union_subset (W.arc j hj) (W.edge j hj)).trans
      (spectatorRoom_subset W.event hj ne))
  · intro actual
    have compact (j : ℝ) : IsCompact (cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j)) := by
      apply IsCompact.union
      · exact isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous
      · exact isCompact_Icc.image (by unfold edge; fun_prop)
    have neighborhood (j : ℝ) : ∃ U : Set Space, IsOpen U ∧ U⊆E.D.room j ∧
        (j=i → U=E.D.room j) ∧
        (j∈E.D.sites → cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j) ⊆ U) ∧
        (j∈E.D.sites → j≠i → Disjoint S (closure U)) := by
      by_cases same : j=i
      · subst j
        exact ⟨E.D.room i,E.D.openRoom _,Subset.rfl,fun _ => rfl,
          fun h => union_subset (E.D.localArc i h) (E.D.localEdge i h),fun _ ne => (ne rfl).elim⟩
      by_cases site : j∈E.D.sites
      · obtain ⟨V,U,ov,ou,sv,su,vu⟩ := normal_separation closed (compact j).isClosed (actual j site same)
        refine ⟨E.D.room j ∩ U,(E.D.openRoom _).inter ou,inter_subset_left,fun eq => (same eq).elim,
          fun _ => subset_inter (union_subset (E.D.localArc _ site) (E.D.localEdge _ site)) su,
          fun _ _ => ?_⟩
        exact (vu.closure_right ov).mono sv (closure_mono inter_subset_right)
      · exact ⟨∅,isOpen_empty,empty_subset _,fun eq => (same eq).elim,
          fun h => (site h).elim,fun h => (site h).elim⟩
    choose U op sub active covers avoids using neighborhood
    let W : RestrictedRooms E i := ⟨U,op,sub,active i rfl,
      fun j hj => subset_union_left.trans (covers j hj),fun j hj => subset_union_right.trans (covers j hj)⟩
    refine ⟨W,disjoint_left.mpr ?_⟩
    intro x sx inside
    obtain ⟨j,hj,room⟩ := mem_iUnion₂.mp inside
    obtain ⟨ne,site⟩ := Finset.mem_erase.mp hj
    exact disjoint_left.mp (avoids j site ne) sx room

private theorem cut_arc_misses_chords (loc : LocalizedLoss K a t i ε E)
    (left : simpleClosure K E.a (E.D.cut i).1) (right : simpleClosure K (E.D.cut i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b)) :
    ∀ j∈E.D.sites, j≠i →
      Disjoint (sourceChord K (eventMarks E i).1 ∪ sourceChord K (eventMarks E i).2)
        (cutArc K (E.D.cut j)) := by
  let l := (E.D.cut i).1
  let r := (E.D.cut i).2
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  have Lb := E.times.2.1.trans E.times.2.2.1
  have span := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  have side {s p q : ℝ} (pq : p<q) (ps : p<s) (sq : s<q) (short : q<p+1)
      (simple : simpleClosure K p q) : K.curve s∉sourceChord K (p,q) := by
    rintro ⟨u,hu,atU⟩
    change edge (K.curve p) (K.curve q) u=K.curve s at atU
    have u0 : 0<u := lt_of_le_of_ne hu.1 (by
      rintro rfl; exact curve_distinct_short K ps (by linarith) (by simpa [edge] using! atU.symm))
    have u1 : u<1 := lt_of_le_of_ne hu.2 (by
      rintro rfl; exact curve_distinct_short K sq (by linarith) (by simpa [edge] using! atU))
    exact (simpleClosure_iff_no_contact pq short).mp simple ⟨s,⟨ps,sq⟩,u,⟨u0,u1⟩,atU.symm⟩
  have inClosed {p q : ℝ} : sourceChord K (p,q) ⊆ closedArc K p q := by
    rintro _ ⟨u,hu,rfl⟩
    refine .inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
    unfold edge; module
  intro j hj ne
  apply disjoint_left.mpr
  rintro _ chord ⟨s,hs,rfl⟩
  have sep := E.D.apart hj loc.active.1 ne
  have outside : s∉Icc l r := fun h => disjoint_left.mp sep
    (E.D.localArc j hj ⟨s,hs,rfl⟩) (E.D.localArc i loc.active.1 ⟨s,h,rfl⟩)
  obtain ⟨aj,jl,jr,jL⟩ := E.D.order j hj
  have as' := aj.trans_le hs.1
  have sb := (hs.2.trans_lt jL).trans Lb
  change K.curve s∈sourceChord K (E.a,l) ∪ sourceChord K (r,E.b) at chord
  rcases lt_or_ge s l with early|later
  · rcases chord with on|on
    · exact side al as' early (by linarith [E.D.order i loc.active.1 |>.2.2.2]) left on
    · exact disjoint_left.mp apart (.inl ⟨s,⟨as'.le,early.le⟩,rfl⟩) (inClosed on)
  · have late : r<s := lt_of_not_ge (fun h => outside ⟨later,h⟩)
    rcases chord with on|on
    · exact disjoint_left.mp apart (inClosed on) (.inl ⟨s,⟨late.le,sb.le⟩,rfl⟩)
    · exact side (rL.trans Lb) late sb (by linarith [E.D.order i loc.active.1 |>.2.1,E.D.order i loc.active.1 |>.2.2.1]) right on

theorem same_event_chord_protection_iff_cut_edges (loc : LocalizedLoss K a t i ε E)
    (left : simpleClosure K E.a (E.D.cut i).1) (right : simpleClosure K (E.D.cut i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b)) :
    let S := sourceChord K (eventMarks E i).1 ∪ sourceChord K (eventMarks E i).2
    (∃ W : RestrictedRooms E i, Disjoint S (spectatorProtection W.event i)) ↔
      ∀ j∈E.D.sites, j≠i → Disjoint S (cutEdge K (E.D.cut j)) := by
  dsimp only
  have closed (m : ℝ × ℝ) : IsClosed (sourceChord K m) :=
    (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  rw [restricted_rooms_clear_iff ((closed _).union (closed _))]
  exact ⟨fun h j hj ne => (h j hj ne).mono_right subset_union_right,
    fun h j hj ne => disjoint_union_right.mpr ⟨cut_arc_misses_chords loc left right apart j hj ne,h j hj ne⟩⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
