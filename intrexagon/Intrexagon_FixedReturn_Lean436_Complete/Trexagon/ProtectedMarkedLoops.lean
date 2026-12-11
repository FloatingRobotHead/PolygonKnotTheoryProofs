import TrexagonCompat
import MarkedSpectatorComponents
import PhysicalWallFixedEvent

namespace Trefoil.OneHole.Extraction
open Set Filter Metric PhysicalWall
open scoped Topology
noncomputable section

structure NaturalLoopClearance {K : AnalyticKnot} (E : Event K) (i : ℝ) : Prop where
  firstSimple : simpleClosure K E.a (E.D.cut i).1
  secondSimple : simpleClosure K (E.D.cut i).2 E.b
  firstClear : Disjoint (returnEdge K E.a (E.D.cut i).1)
    (spectatorSupport K (E.D.sites.filter (fun j => j < i)) E.D.cut)
  secondClear : Disjoint (returnEdge K (E.D.cut i).2 E.b)
    (spectatorSupport K (E.D.sites.filter (fun j => i < j)) E.D.cut)
  apart : Disjoint
    (closedArc K E.a (E.D.cut i).1 ∪ installedChords K (E.D.sites.filter (fun j => j < i)) E.D.cut)
    (closedArc K (E.D.cut i).2 E.b ∪ installedChords K (E.D.sites.filter (fun j => i < j)) E.D.cut)

theorem protected_event_natural_loops_split {K : AnalyticKnot} (np : ¬LiesInPlane K)
    (E : Event K) {i : ℝ} (hi : i∈E.D.sites) (geometry : NaturalLoopClearance E i)
    (frequent : ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
      EverySpectatorEditSplits K i E z) :
    SphereSeparated
      (multiShortcut K (E.D.cut i).2 E.b (E.D.sites.filter (fun j => i < j)) E.D.cut)
      (multiShortcut K E.a (E.D.cut i).1 (E.D.sites.filter (fun j => j < i)) E.D.cut) := by
  classical
  obtain ⟨al,li,ir,rL⟩ := E.D.order i hi
  obtain ⟨_,lp,pb,bq,qr,Ra⟩ := E.times
  apply edited_pair_split_of_frequent_private_cuts_reversed K np al (li.trans ir)
    (rL.trans (lp.trans pb)) ((bq.trans qr).trans Ra)
    geometry.firstSimple geometry.secondSimple _ _ E.D.cut
  · intro j hj
    obtain ⟨site,earlier⟩ := Finset.mem_filter.mp hj
    exact ⟨(E.D.order j site).1,E.D.cut_order site hi earlier⟩
  · intro j hj
    obtain ⟨site,later⟩ := Finset.mem_filter.mp hj
    exact ⟨E.D.cut_order hi site later,(E.D.order j site).2.2.2.trans (lp.trans pb)⟩
  · exact geometry.firstClear
  · exact geometry.secondClear
  · exact geometry.apart
  · apply frequent.mono
    rintro z ⟨cut,split⟩
    exact ⟨cut,split _ _ (fun j hj => Finset.mem_filter.mp hj)
      (fun j hj => Finset.mem_filter.mp hj)⟩

theorem protected_marked_natural_pair_split {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {E : Event K} (C : Tangle.MarkedCrossingChart E.toCrossingWindow) (geometry : NaturalLoopClearance E C.i)
    (frequent : ∃ᶠ z : Marks in 𝓝 (eventMarks E C.i),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
      EverySpectatorEditSplits K C.i E z) :
    SphereSeparated
      (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪ returnEdge K (E.D.cut C.i).2 E.b)
      (E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪ returnEdge K E.a (E.D.cut C.i).1) := by
  rw [C.early_natural_loop,C.late_natural_loop]
  exact protected_event_natural_loops_split np E C.site geometry frequent

end
end Trefoil.OneHole.Extraction
