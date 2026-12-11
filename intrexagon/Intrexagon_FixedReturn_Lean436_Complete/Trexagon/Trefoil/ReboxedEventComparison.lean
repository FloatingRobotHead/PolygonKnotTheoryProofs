import TrexagonCompat
import Trefoil.PhysicalEditProtection
import Trefoil.PhysicalBandSphereData
import Trefoil.UniformMovingPassage

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle PhysicalWall
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i ε : ℝ} {E : Event K}

theorem RestrictedRooms.inputs (W : RestrictedRooms E i) (loc : LocalizedLoss K a t i ε E)
    {D : ContactRuling K a t} {G : RegressionHit D.tracking} {C : MarkedCrossingChart E.toCrossingWindow}
    (h : MovingEventInputs D G E C i) :
    MovingEventInputs D G W.event (W.chart C (C.active_site_eq loc)) i := by
  let C' := W.chart C (C.active_site_eq loc)
  have label : C'.i=i := C.active_site_eq loc
  have loc' := W.localized loc
  refine ⟨?_,spectatorProtection_compact loc',?_,?_,h.caps⟩
  · exact ⟨h.labels.chartSite,h.labels.crossingTime,h.labels.sourceMarks,h.labels.terminal,
      h.labels.position,h.labels.focus,h.labels.sites⟩
  · intro j hj ne; exact spectatorRoom_subset W.event hj (by simpa only [label] using! (show j≠C'.i from ne))
  · change Disjoint (W.event.D.room C'.i) (spectatorProtection W.event i)
    rw [label]; exact activeRoom_disjoint_protection W.event loc'.active.1

theorem MovingEventInputs.central_split_of_clear_edits {D : ContactRuling K a t} {G : RegressionHit D.tracking}
    {C : MarkedCrossingChart E.toCrossingWindow} (h : MovingEventInputs D G E C i)
    (loc : LocalizedLoss K a t i ε E)
    (left : simpleClosure K E.a (E.D.cut i).1) (right : simpleClosure K (E.D.cut i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b))
    (edges : ∀ j∈E.D.sites, j≠i → Disjoint
      (sourceChord K (eventMarks E i).1 ∪ sourceChord K (eventMarks E i).2) (cutEdge K (E.D.cut j)))
    (frequent : FrequentEventSplits C) (strips : CapStripClear C) :
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  obtain ⟨W,clear⟩ := (same_event_chord_protection_iff_cut_edges loc left right apart).mpr edges
  let C' := W.chart C (C.active_site_eq loc)
  have label : C'.i=i := C.active_site_eq loc
  have left' : simpleClosure K W.event.a (W.event.D.cut C'.i).1 := by
    rw [label]; exact left
  have right' : simpleClosure K (W.event.D.cut C'.i).2 W.event.b := by
    rw [label]; exact right
  have apart' : Disjoint (closedArc K W.event.a (W.event.D.cut C'.i).1)
      (closedArc K (W.event.D.cut C'.i).2 W.event.b) := by
    rw [label]; exact apart
  have clearL : Disjoint (edge (K.curve W.event.a) (K.curve (W.event.D.cut C'.i).1) '' Icc 0 1)
      (spectatorProtection W.event i) := by
    rw [label]; exact clear.mono_left subset_union_left
  have clearR : Disjoint (edge (K.curve (W.event.D.cut C'.i).2) (K.curve W.event.b) '' Icc 0 1)
      (spectatorProtection W.event i) := by
    rw [label]; exact clear.mono_left subset_union_right
  exact (W.inputs loc h).central_split E.nonplanar left' right' apart' clearL clearR frequent strips

theorem MovingEventInputs.comparison_of_clear_edits {D : ContactRuling K a t} {G : RegressionHit D.tracking}
    {C : MarkedCrossingChart E.toCrossingWindow} (h : MovingEventInputs D G E C i)
    (loc : LocalizedLoss K a t i ε E)
    (left : simpleClosure K E.a (E.D.cut i).1) (right : simpleClosure K (E.D.cut i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b))
    (edges : ∀ j∈E.D.sites, j≠i → Disjoint
      (sourceChord K (eventMarks E i).1 ∪ sourceChord K (eventMarks E i).2) (cutEdge K (E.D.cut j)))
    (frequent : FrequentEventSplits C) (strips : CapStripClear C)
    (spheres : SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) →
      UnknottedSliceBandSpheres C true) {η : ℝ} (pos : 0<η) :
    ∃ d ∈ Ioo (0:ℝ) η, ∃ P : EventComparison E, P.leftTime=E.b-d ∧ P.rightTime=E.b+d := by
  have split := h.central_split_of_clear_edits loc left right apart edges frequent strips
  obtain ⟨U,near,status⟩ := moving_event_status_near D loc C split (spheres split)
  obtain ⟨d,hd,P,l,r,_,_⟩ := eventComparison_of_punctured_status E near status pos
  exact ⟨d,hd,P,l,r⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
