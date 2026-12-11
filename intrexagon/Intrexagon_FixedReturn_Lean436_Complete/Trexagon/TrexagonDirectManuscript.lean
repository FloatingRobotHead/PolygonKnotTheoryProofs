import TrexagonCompat
import TrexagonRemainingInversion
import TrexagonClassifiedTwoSiteCube
import TrexagonInvertedCubeConclusion
import ManuscriptStatement

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Nondevelopable Chunk9 DirectSectors
open TrexagonTransfer.MarkedBandBall.DirectPin

theorem unaligned_rank_three_excluded {K : AnalyticKnot} {a t i : ℝ}
    (D : ContactRuling K a t) (sel : Selected K a t i)
    (rank : rulingDet K D.tracking.endpoint a≠0) (free : ¬HasTrefoilHexagon K)
    (unaligned : ¬Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t)) : False := by
  obtain ⟨F,C,B,P,hC,hB,order,inv,mixed,sector,sites,R,inside,box⟩ :=
    classified_two_site_cube D sel rank free unaligned
  have c : P.diagram.site 0 = C := congrFun sites 0
  have b : P.diagram.site 1 = B := congrFun sites 1
  exact inverted_cube_excluded F P sel (by rwa [c,b]) (by rwa [c,b])
    (by rwa [c,b]) (by simpa only [c,b] using! sector) inside box

theorem direct_main_claim : MainClaim := by
  intro K knotted
  by_contra free
  obtain ⟨a,t,i,D,sel,_,_,rank,unaligned⟩ :=
    counterexample_has_unaligned_rank_three K knotted free
  exact unaligned_rank_three_excluded D sel rank free unaligned

theorem direct_circle_claim : Manuscript.CircleClaim :=
  Manuscript.mainClaim_iff_circleClaim.mp direct_main_claim

theorem direct_manuscript_claim : Manuscript.ManuscriptClaim :=
  Manuscript.mainClaim_iff_manuscriptClaim.mp direct_main_claim

end Trefoil.OneHole.Extraction.DirectAligned
