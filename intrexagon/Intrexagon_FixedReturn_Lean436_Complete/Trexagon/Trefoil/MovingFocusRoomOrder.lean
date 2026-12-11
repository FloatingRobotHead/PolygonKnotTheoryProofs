import TrexagonCompat
import Trefoil.SpectatorRoomChoice
import Trefoil.RetainedChordIncidence

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set PhysicalWall Chunk9
open private on_one_limiting_side from Trefoil.SpectatorRoomChoice
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem limiting_chord_membership_by_site_order
    (site : i ∈ physicalSites K a t) (span : t < a+1)
    (aligned : Aligned (source K a t) (axis K a t))
    {j : ℝ} (hj : j ∈ physicalSites K a t) (ne : j ≠ i) :
    (K.curve j ∈ sourceChord K (a,i) ↔ j < i) ∧
    (K.curve j ∈ sourceChord K (i,t) ↔ i < j) := by
  obtain ⟨earlyArc,lateArc⟩ := aligned_mixed_hit_times site span aligned
  have left (earlier : j < i) : K.curve j ∉ sourceChord K (i,t) := by
    intro hit
    have member : j ∈ chordHitTimes K (a,i) (i,t) := ⟨⟨hj.1.1.le,earlier.le⟩,hit⟩
    rw [earlyArc] at member
    exact ne member
  have right (later : i < j) : K.curve j ∉ sourceChord K (a,i) := by
    intro hit
    have member : j ∈ chordHitTimes K (i,t) (a,i) := ⟨⟨later.le,hj.1.2.le⟩,hit⟩
    rw [lateArc] at member
    exact ne member
  have either := on_one_limiting_side site hj
  rcases lt_or_gt_of_ne ne with earlier | later
  · exact ⟨⟨fun _ => earlier,fun _ => either.resolve_right (left earlier)⟩,
      ⟨fun hit => (left earlier hit).elim,fun h => (earlier.asymm h).elim⟩⟩
  · exact ⟨⟨fun hit => (right later hit).elim,fun h => (later.asymm h).elim⟩,
      ⟨fun _ => later,fun _ => either.resolve_left (right later)⟩⟩

theorem full_room_clearance_by_site_order
    (sel : Selected K a t i) (aligned : Aligned (source K a t) (axis K a t)) :
    ((∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
        Disjoint (sourceChord K (eventMarks E i).1) (spectatorProtection E i)) ↔
      ∀ j ∈ physicalSites K a t, i ≤ j) ∧
    ((∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
        Disjoint (sourceChord K (eventMarks E i).2) (spectatorProtection E i)) ↔
      ∀ j ∈ physicalSites K a t, j ≤ i) := by
  have early := uniform_room_clearance_iff_no_limiting_center sel.loss Prod.fst continuous_fst
  have late := uniform_room_clearance_iff_no_limiting_center sel.loss Prod.snd continuous_snd
  have order := fun {j} (hj : j ∈ physicalSites K a t) (ne : j≠i) =>
    limiting_chord_membership_by_site_order sel.active sel.loss.in_source_turn.2 aligned hj ne
  constructor
  · refine early.trans ⟨?_,?_⟩
    · intro absent j hj
      exact le_of_not_gt fun earlier => absent j hj earlier.ne ((order hj earlier.ne).1.mpr earlier)
    · intro first j hj ne hit
      exact (not_lt_of_ge (first j hj)) ((order hj ne).1.mp hit)
  · refine late.trans ⟨?_,?_⟩
    · intro absent j hj
      exact le_of_not_gt fun later => absent j hj later.ne' ((order hj later.ne').2.mpr later)
    · intro last j hj ne hit
      exact (not_lt_of_ge (last j hj)) ((order hj ne).2.mp hit)

noncomputable def sectionEChord {E : Event K} (C : Tangle.MarkedCrossingChart E.toCrossingWindow)
    (late : Bool) : Set Space :=
  sourceChord K (if late then (eventMarks E C.i).2 else (eventMarks E C.i).1)

private theorem closest_points (A B : Set Space) (ha : IsCompact A) (hb : IsCompact B)
    (ma : A.Nonempty) (mb : B.Nonempty) :
    ∃ p : Space × Space, p.1 ∈ A ∧ p.2 ∈ B ∧
      ∀ x∈A, ∀ y∈B, dist p.1 p.2 ≤ dist x y := by
  obtain ⟨x,hx,lowest⟩ := ha.exists_isMinOn ma (Metric.continuous_infDist_pt B).continuousOn
  obtain ⟨y,hy,realized⟩ := hb.exists_infDist_eq_dist mb x
  refine ⟨(x,y),hx,hy,?_⟩
  intro u hu v hv
  change dist x y ≤ dist u v
  rw [←realized]
  exact (lowest hu).trans (Metric.infDist_le_dist_of_mem hv)

theorem nearest_spectator_room_pairs {E : Event K} {δ : ℝ}
    (loc : LocalizedLoss K a t i δ E) (C : Tangle.MarkedCrossingChart E.toCrossingWindow) :
    ∃ pair : Bool → (E.D.sites.erase i) → Space × Space,
      (∀ e j, (pair e j).1 ∈ sectionEChord C e ∧ (pair e j).2 ∈ closure (E.D.room j) ∧
        ∀ x∈sectionEChord C e, ∀ y∈closure (E.D.room j),
          dist (pair e j).1 (pair e j).2 ≤ dist x y) ∧
      (∀ e, Disjoint (sectionEChord C e) (spectatorProtection E i) ↔
        ∀ j, 0 < dist (pair e j).1 (pair e j).2) := by
  classical
  have pick (e : Bool) (j : E.D.sites.erase i) :
      ∃ p : Space × Space, p.1 ∈ sectionEChord C e ∧ p.2 ∈ closure (E.D.room j) ∧
        ∀ x∈sectionEChord C e, ∀ y∈closure (E.D.room j), dist p.1 p.2 ≤ dist x y := by
    have chord : IsCompact (sectionEChord C e) := isCompact_Icc.image (by unfold edge; fun_prop)
    have chordPoint : (sectionEChord C e).Nonempty := (nonempty_Icc.mpr zero_le_one).image _
    have roomSub : closure (E.D.room j) ⊆ spectatorProtection E i :=
      fun _ h => mem_iUnion₂.mpr ⟨j,j.property,h⟩
    have room := (spectatorProtection_compact loc).of_isClosed_subset isClosed_closure roomSub
    have site := (Finset.mem_erase.mp j.property).2
    obtain ⟨_,before,after,_⟩ := E.D.order j site
    have roomPoint : (closure (E.D.room j)).Nonempty :=
      ⟨K.curve j,subset_closure (E.D.localArc j site ⟨j,⟨before.le,after.le⟩,rfl⟩)⟩
    exact closest_points _ _ chord room chordPoint roomPoint
  choose pair best using pick
  refine ⟨pair,best,?_⟩
  intro e
  constructor
  · intro apart j
    apply dist_pos.mpr
    intro equal
    have room := (best e j).2.1
    rw [←equal] at room
    exact disjoint_left.mp apart (best e j).1 (mem_iUnion₂.mpr ⟨j,j.property,room⟩)
  · intro positive
    apply disjoint_left.mpr
    intro x onChord inRoom
    obtain ⟨j,hj,inside⟩ := mem_iUnion₂.mp inRoom
    let k : E.D.sites.erase i := ⟨j,hj⟩
    have bounds := (best e k).2.2 x onChord x inside
    rw [dist_self] at bounds
    exact (not_lt_of_ge bounds) (positive k)

end
end Trefoil.OneHole.Extraction.ProofBlocks
