import TrexagonCompat
import Trefoil.ClassifiedNondevelopable
import TrexagonSamplingWallSectors

namespace Trefoil.DirectSectors
open Set Nondevelopable OneHole.Extraction
noncomputable section

theorem tracked_wall_tangent {K : AnalyticKnot} {a d : ℝ}
    (R : FullLineTracking K a d) (F : WallData K a d)
    (rank : rulingDet K R.endpoint a ≠ 0)
    (uEq : F.U=deriv K.curve a)
    (wEq : F.W=deriv R.endpoint a • deriv K.curve d-deriv K.curve a)
    (s x : ℝ) (hit : K.curve s=edge (K.curve a) (K.curve d) x) :
    ∃ v, v≠0 ∧ TangentAt K (K.curve d-K.curve a) F.U F.W s x v := by
  obtain ⟨P⟩ := R.hit hit
  rw [uEq,wEq]
  exact P.nondevelopable_tangent rank

end
end Trefoil.DirectSectors
