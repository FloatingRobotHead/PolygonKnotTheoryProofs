import TrexagonCompat
import TrexagonMarkedConeBuffers
import AlignedRecurringEventContradiction
import Trefoil.ClassifiedPhysicalCube

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set PhysicalWall Chunk9

theorem aligned_loss_excluded {K : AnalyticKnot} {a t i : ℝ}
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (D : ContactRuling K a t) (sel : Selected K a t i) (good : GoodPlaneAnchor K a)
    (ord : Aligned (source K a t) (axis K a t)) : False := by
  apply exclude_recurring_marked_event knotted sel.loss good D free
  intro j site
  have ht := sel.loss.in_source_turn
  obtain ⟨fan⟩ := D.fans j ⟨site.1.1,site.1.2.trans ht.2⟩
  exact marked_cone_buffers sel.anchor ht sel.exposed ord site fan

end Trefoil.OneHole.Extraction.DirectAligned
