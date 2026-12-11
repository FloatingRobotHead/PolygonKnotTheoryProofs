import TrexagonCompat
import TrexagonDirectAligned
import CentralCornerTraces
import FocusCasesEditedClosures
import Trefoil.SimultaneousGoodPlaneCuts
import Trefoil.MovingFocusEventComparison
import Trefoil.SingleSiteChartTrace

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : Event K}

noncomputable def earlyCorner (C : MarkedCrossingChart E.toCrossingWindow) : Set Space :=
  asymmetricCorner C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1)
    (C.radius/C.w) (C.radius/C.v) '' Icc (-1:ℝ) 1

noncomputable def lateCorner (C : MarkedCrossingChart E.toCrossingWindow) : Set Space :=
  asymmetricCorner C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2)
    (C.radius/(1-C.w)) (C.radius/(1-C.v)) '' Icc (-1:ℝ) 1

noncomputable def secants (E : Event K) (F : Finset ℝ) : Set Space :=
  ⋃ j ∈ (F : Set ℝ), cutEdge K (E.D.cut j)

theorem compact_secants (E : Event K) (F : Finset ℝ) : IsCompact (secants E F) := by
  apply F.finite_toSet.isCompact_biUnion
  intro j _
  exact isCompact_Icc.image (show Continuous (edge (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2)) by
    unfold edge; fun_prop)

private theorem compact_corner (X A B : Space) (u v : ℝ) :
    IsCompact (asymmetricCorner X A B u v '' Icc (-1:ℝ) 1) := by
  apply isCompact_Icc.image
  unfold asymmetricCorner
  fun_prop

noncomputable def earlyBuffer (C : MarkedCrossingChart E.toCrossingWindow) : Set Space :=
  earlyCorner C ∪ secants E (E.D.earlierSites C.i)

noncomputable def lateBuffer (C : MarkedCrossingChart E.toCrossingWindow) : Set Space :=
  lateCorner C ∪ secants E (E.D.laterSites C.i)

theorem compact_buffers (C : MarkedCrossingChart E.toCrossingWindow) :
    IsCompact (earlyBuffer C) ∧ IsCompact (lateBuffer C) :=
  ⟨(compact_corner ..).union (compact_secants E _),
    (compact_corner ..).union (compact_secants E _)⟩

theorem trace_inclusions (C : MarkedCrossingChart E.toCrossingWindow)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v) :
    C.componentTrace E.b false ⊆ closedArc K E.a (E.D.cut C.i).1 ∪ earlyBuffer C ∧
    C.componentTrace E.b true ⊆ closedArc K (E.D.cut C.i).2 E.b ∪ lateBuffer C := by
  constructor
  · rw [C.central_early_corner_trace aff,E.D.editedSource_early_image C.site]
    rintro x ((⟨s,hs,rfl⟩|sides)|corner)
    · exact .inl (.inl ⟨s,hs.1,rfl⟩)
    · exact .inr (.inr sides)
    · exact .inr (.inl corner)
  · have Lb := (E.times.2.1.trans E.times.2.2.1).le
    rw [C.central_late_corner_trace aff,E.D.editedSource_late_image C.site Lb]
    rintro x ((⟨s,hs,rfl⟩|sides)|corner)
    · exact .inl (.inl ⟨s,hs.1,rfl⟩)
    · exact .inr (.inr sides)
    · exact .inr (.inl corner)

theorem fixed_site_with_marked_buffers {a t i : ℝ}
    (knotted : ¬IsUnknot (range K.curve)) (loss : LossAtAllScales K a t i)
    (good : GoodPlaneAnchor K a) (D : ContactRuling K a t) :
    ∃ j ∈ physicalSites K a t, ∀ ε>0, ∃ E : Event K,
      LocalizedLoss K a t j ε E ∧ ∃ (fan : Slide.SourceFan K E.a E.b)
      (C : MarkedCrossingChart E.toCrossingWindow) (G : GoodCut K),
      C.i=j ∧ PrivateCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G ∧
      (∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v) ∧
      C.componentTrace E.b false ⊆ closedArc K E.a (E.D.cut C.i).1 ∪ earlyBuffer C ∧
      C.componentTrace E.b true ⊆ closedArc K (E.D.cut C.i).2 E.b ∪ lateBuffer C := by
  obtain ⟨j,site,events⟩ := fixed_site_with_exact_private_cuts knotted loss good D
  refine ⟨j,site,?_⟩
  intro ε ep
  obtain ⟨E,loc,cuts⟩ := events ε ep
  obtain ⟨fan⟩ := ProofBlocks.sourceFan_at_localized_event D loc
  obtain ⟨C,aff,_⟩ := chart_circles_with_affine_center fan
  obtain ⟨G,geo⟩ := cuts C.i C.site
  have bs : E.b ∈ Icc E.L E.R :=
    ⟨(E.times.2.1.trans E.times.2.2.1).le,(E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  obtain ⟨v,w,_⟩ := C.central_fraction_bounds
  exact ⟨E,loc,fan,C,G,C.active_site_eq loc,geo E.b ⟨bs,C.v,v,C.w,w,C.crossing⟩,
    aff,trace_inclusions C aff⟩

theorem exclude_marked_event {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    {G : GoodCut K} (cut : PrivateCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G)
    (noHex : ¬ HasTrefoilHexagon K)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve E.b) (lateBuffer C))
      (closedArc K E.a (E.D.cut C.i).1 ∪ earlyBuffer C))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve E.b) (closedArc K (E.D.cut C.i).2 E.b))
      (earlyBuffer C)) : False := by
  obtain ⟨ce,cl⟩ := compact_buffers C
  obtain ⟨early,late⟩ := trace_inclusions C aff
  exact exclude_event_of_private_buffers E C fan aff cut noHex cl ce lateClear earlyClear late early

end
end Trefoil.OneHole.Extraction.DirectAligned
