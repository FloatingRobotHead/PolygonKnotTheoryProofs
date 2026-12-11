import TrexagonCompat
import TrexagonAlignedLossExclusion
import Trefoil.CurvedRulingSelection
import Trefoil.MovingFocusCompletion

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set PhysicalWall ProofBlocks Chunk9

theorem counterexample_has_unaligned_rank_three (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ (a t i : ℝ) (D : ContactRuling K a t), Selected K a t i ∧ GoodPlaneAnchor K a ∧
      (∃ j ∈ physicalSites K a t, j≠i) ∧ rulingDet K D.tracking.endpoint a ≠ 0 ∧
        ¬ Aligned (source K a t) (axis K a t) := by
  obtain ⟨a,t,i,D,sel,good,multiple,cases⟩ := selected_cases_with_stationary_model K knotted free
  have unaligned := aligned_loss_excluded knotted free D sel good
  have ht := sel.loss.in_source_turn
  rcases cases with rank|stationary|moving
  · exact ⟨a,t,i,D,sel,good,multiple,rank.1,unaligned⟩
  · exact (unaligned ((stationary_order_or_trefoil_of_models sel stationary.2.2).resolve_right free)).elim
  · obtain ⟨G⟩ := moving.2
    by_cases terminal : G.u=t
    · exact (unaligned (G.endpoint_alignment_original D terminal sel.anchor ht free)).elim
    by_cases retained : G.u∈physicalSites K a t
    · exact (unaligned (G.retained_alignment D sel.anchor ht retained free)).elim
    · exact ((G.unretained_excludes_loss sel.anchor sel.exposed ht terminal retained) sel.loss).elim

end Trefoil.OneHole.Extraction.DirectAligned
