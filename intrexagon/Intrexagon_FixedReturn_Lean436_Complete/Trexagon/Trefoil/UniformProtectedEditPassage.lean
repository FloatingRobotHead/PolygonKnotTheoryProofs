import TrexagonCompat
import Trefoil.ReboxedEventComparison
import TrexagonAlignmentCheck

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle PhysicalWall Chunk9
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem uniform_comparisons_of_clear_edits (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (sel : Selected K a t i) (free : ¬HasTrefoilHexagon K)
    (remaining : ∃ ρ>0, ∀ E : Event K, LocalizedLoss K a t i ρ E →
      ∃ C : MarkedCrossingChart E.toCrossingWindow, MovingEventInputs D G E C i ∧
        simpleClosure K (E.D.cut i).2 E.b ∧
        (∀ j∈E.D.sites, j≠i → Disjoint
          (sourceChord K (eventMarks E i).1 ∪ sourceChord K (eventMarks E i).2) (cutEdge K (E.D.cut j))) ∧
        CapStripClear C ∧
        (SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) → UnknottedSliceBandSpheres C true)) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E → ∀ η>0, ∃ d∈Ioo (0:ℝ) η,
      ∃ P : EventComparison E, P.leftTime=E.b-d ∧ P.rightTime=E.b+d := by
  obtain ⟨ρ,rp,data⟩ := remaining
  obtain ⟨d,dp,lefts⟩ := early_closure_on_all_events (i:=i) D sel.loss.in_source_turn.2
  obtain ⟨s,sp,both⟩ := moving_focus_all_event_edits_and_disjointness D G sel free
  refine ⟨min ρ (min d s),lt_min rp (lt_min dp sp),?_⟩
  intro E loc η pos
  obtain ⟨C,h,right,edges,strips,spheres⟩ := data E (loc.mono (min_le_left ..))
  have early := lefts E (loc.mono ((min_le_right ..).trans (min_le_left ..))) C
  obtain ⟨freq,apart⟩ := both E (loc.mono ((min_le_right ..).trans (min_le_right ..))) C
  rw [C.active_site_eq loc] at early apart
  exact h.comparison_of_clear_edits loc early right apart edges freq strips spheres pos

end
end Trefoil.OneHole.Extraction.ProofBlocks
