import TrexagonCompat
import StationaryConeSymmetry
import StationaryConeInversions

namespace Trefoil.Cone
open Set
noncomputable section

theorem stationary_interior_inversion_lower {K : AnalyticKnot}
    {xB xC xD α γ β δ : ℝ}
    (hB : 0<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α 0 xB) (C : LateralHit K γ xC xB)
    (B : ApexHit K β xB) (D : LateralHit K δ xD xB)
    (adverse : B.vertical 0<0) : HasTrefoilHexagon K := by
  have A' : LateralHit (reverseCone K xD) (-δ) 0 (xD-xB) := by
    simpa using! D.reversed xD
  have D' : LateralHit (reverseCone K xD) (-α) xD (xD-xB) := by
    simpa using! A.reversed xD
  apply reverseCone_trexagon (d := xD)
  exact stationary_interior_inversion (by linarith) (by linarith) (by linarith)
    (neg_lt_neg bd) (neg_lt_neg cb) (neg_lt_neg ac) (by linarith)
    A' (B.reversed xD) (C.reversed xD) D'
    (by simpa only [ApexHit.reversed_vertical] using! adverse)

theorem stationary_initial_endpoint_inversion {K : AnalyticKnot}
    {p xB xC xD α γ β δ : ℝ}
    (hB : p<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : ApexHit K α p) (C : LateralHit K γ xC p)
    (B : LateralHit K β xB p) (D : LateralHit K δ xD p) :
    HasTrefoilHexagon K := by
  have A' : LateralHit (reverseCone K xD) (-δ) 0 (xD-p) := by
    simpa using! D.reversed xD
  apply reverseCone_trexagon (d := xD)
  exact stationary_endpoint_inversion (by linarith) (by linarith) (by linarith)
    (neg_lt_neg bd) (neg_lt_neg cb) (neg_lt_neg ac) (by linarith)
    A' (B.reversed xD) (C.reversed xD) (A.reversed xD)

end
end Trefoil.Cone
