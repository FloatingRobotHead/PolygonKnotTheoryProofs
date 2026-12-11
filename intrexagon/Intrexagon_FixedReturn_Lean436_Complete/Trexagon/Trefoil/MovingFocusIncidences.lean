import TrexagonCompat
import Trefoil.CapSegmentTest

namespace Trefoil.Tangle.MarkedCrossingChart
open Set OneHole OneHole.Extraction OneHole.Extraction.ProofBlocks
open private cap_in_attachment_sector from Trefoil.ActualCapClearance
noncomputable section
variable {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)

private theorem two_cap_parameters :
    ∃ pick : Bool → Space → Space → ℝ, ∀ (e : Bool) (U V : Space),
      (∃ q∈Icc (0:ℝ) 1, edge U V q∈C.labelledCapRegion e) ↔
      pick e U V∈Icc (0:ℝ) 1 ∧ edge U V (pick e U V)∈C.labelledCapRegion e := by
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  let velocity := deriv K.curve E.b
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have time : E.b∈Icc E.L E.R :=
    ⟨(E.times.2.1.trans E.times.2.2.1).le,(E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ind := E.D.transverse C.i C.site E.b ⟨time,C.v,hv,C.w,hw,C.crossing⟩
  obtain ⟨ip,iq⟩ := corner_directions_independent A B P Q X velocity hw hv C.crossing rfl ind
  obtain ⟨early,ep⟩ := sweptCap_segment_test velocity X A P ip C.centralLowerFraction
  obtain ⟨late,lp⟩ := sweptCap_segment_test velocity X B Q iq C.centralLowerFraction
  exact ⟨fun e => if e then late else early, fun e => by cases e <;> first | exact ep | exact lp⟩

theorem late_closure_and_strips_tests :
    ∃ (N : Space →L[ℝ] ℝ) (level : ℝ) (hits : Finset ℝ)
      (pick : Bool → Space → Space → ℝ), N ≠ 0 ∧
      (∀ s, s∈hits ↔ s∈Icc E.a E.b ∧ N (K.curve s)=level) ∧
      (simpleClosure K (E.D.cut C.i).2 E.b ↔
        ∀ s∈hits, s∈Icc (E.D.cut C.i).2 E.b →
          K.curve s∉edge (K.curve E.b) (K.curve (E.D.cut C.i).2) '' Ioo 0 1) ∧
      (CapStripClear C ↔
        (∀ s∈hits, s∈E.D.retainedParams E.b → K.curve s∉C.physicalCapRegion) ∧
        ∀ j∈E.D.sites.erase C.i, ∀ e : Bool,
          let U := K.curve (E.D.cut j).1
          let V := K.curve (E.D.cut j).2
          let q := pick e U V
          q∈Icc (0:ℝ) 1 → edge U V q∉C.labelledCapRegion e) := by
  classical
  obtain ⟨N,level,nz,plane⟩ := C.attachment_plane
  let S := {s ∈ Icc E.a E.b | N (K.curve s)=level}
  have finite : S.Finite := finite_plane_hits K E.nonplanar N nz level E.a E.b
  obtain ⟨pick,sample⟩ := C.two_cap_parameters
  refine ⟨N,level,finite.toFinset,pick,nz,fun _ => finite.mem_toFinset,?_,?_⟩
  · constructor
    · intro simple s _ inLate hit
      exact disjoint_left.mp simple hit ⟨s,inLate,rfl⟩
    · intro pass
      apply disjoint_left.mpr
      rintro x hit ⟨s,inLate,rfl⟩
      have lies : K.curve s∈C.attachmentSectors :=
        mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨zero_lt_one,.inr (.inr hit)⟩⟩⟩
      obtain ⟨ap,pi,iq,_⟩ := E.D.order C.i C.site
      have time : s∈Icc E.a E.b := ⟨(ap.trans (pi.trans iq)).le.trans inLate.1,inLate.2⟩
      exact pass s (finite.mem_toFinset.mpr ⟨time,plane _ lies⟩) inLate hit
  · rw [C.capStripClear_iff_disjoint]
    have regions : C.physicalCapRegion=C.labelledCapRegion false ∪ C.labelledCapRegion true := rfl
    have part (e : Bool) : C.labelledCapRegion e ⊆ C.physicalCapRegion := by
      rw [regions]; cases e
      · exact subset_union_left
      · exact subset_union_right
    constructor
    · intro apart
      constructor
      · intro s _ hs cap
        exact disjoint_left.mp apart cap (.inl ⟨s,hs,rfl⟩)
      · intro j hj e
        dsimp only
        intro qin cap
        exact disjoint_left.mp apart (part e cap)
          (.inr (mem_iUnion₂.mpr ⟨j,hj,_,qin,rfl⟩))
    · rintro ⟨onSource,onEdits⟩
      apply disjoint_left.mpr
      rintro x cap (⟨s,hs,rfl⟩ | inEdit)
      · exact onSource s (finite.mem_toFinset.mpr ⟨hs.1,plane _ (cap_in_attachment_sector C cap)⟩) hs cap
      · obtain ⟨j,hj,q,hq,rfl⟩ := mem_iUnion₂.mp inEdit
        have reject (e : Bool) (hit : edge (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2) q∈
            C.labelledCapRegion e) : False := by
          obtain ⟨inside,atPick⟩ := (sample e _ _).mp ⟨q,hq,hit⟩
          exact onEdits j hj e inside atPick
        exact cap.elim (reject false) (reject true)

end
end Trefoil.Tangle.MarkedCrossingChart
