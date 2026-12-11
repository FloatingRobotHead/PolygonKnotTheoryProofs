import TrexagonCompat
import ManuscriptStatement
import Trexagon

namespace Trefoil.Manuscript

theorem manuscript_from_smoothing_transfer (transfer : OneHole.SmoothingTransfer) :
    ManuscriptClaim :=
  mainClaim_iff_manuscriptClaim.mp (OneHole.Extraction.main_from_smoothing_transfer transfer)

theorem smoothingTransfer_iff_manuscriptClaim :
    OneHole.SmoothingTransfer ↔ ManuscriptClaim := by
  refine ⟨manuscript_from_smoothing_transfer, ?_⟩
  intro h K knotted _
  exact Or.inr (mainClaim_iff_manuscriptClaim.mpr h K knotted)

end Trefoil.Manuscript
