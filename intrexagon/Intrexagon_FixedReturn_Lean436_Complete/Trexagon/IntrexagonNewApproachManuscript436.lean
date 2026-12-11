import IntrexagonNewApproach436
import ManuscriptStatement

/-! Circle-domain and manuscript statements of the original-arc proof. -/

namespace Trefoil.Intrexagon

theorem circleClaim : Manuscript.CircleClaim :=
  Manuscript.mainClaim_iff_circleClaim.mp mainClaim

theorem manuscriptClaim : Manuscript.ManuscriptClaim :=
  Manuscript.mainClaim_iff_manuscriptClaim.mp mainClaim

end Trefoil.Intrexagon
