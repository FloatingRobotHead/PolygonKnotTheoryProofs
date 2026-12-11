import TrexagonCompat
import Trefoil.MovingFocusCompletion
import Trefoil.UniformMovingPassage

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Tangle Chunk9
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem moving_focus_all_event_edits_and_disjointness
    (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (selected : Selected K a t i) (noHex : ¬HasTrefoilHexagon K) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        FrequentEventSplits C ∧
        Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b) := by
  obtain ⟨M,order⟩ := classified_focus_order D G selected noHex
  obtain ⟨δ,pos,all⟩ := classified_uniform_closure_and_edits D G M order selected noHex
  refine ⟨δ,pos,fun E loc C => ?_⟩
  rcases (all E loc C).2 with done | exceptional
  · exact done
  · exact (exceptional.2.2.2 (G.retained_alignment D selected.anchor selected.loss.in_source_turn
      exceptional.1 noHex)).elim

end
end Trefoil.OneHole.Extraction.ProofBlocks
