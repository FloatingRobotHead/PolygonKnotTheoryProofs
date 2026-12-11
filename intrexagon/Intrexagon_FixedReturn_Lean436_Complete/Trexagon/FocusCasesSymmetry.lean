import TrexagonCompat
import StationaryConeSymmetry
import FocusCasesInversions

namespace Trefoil.FocusCases
open Set Filter Cone
open scoped Topology
noncomputable section

noncomputable def FocalHit.reversed {K : AnalyticKnot} {τ p : ℝ}
    (G : FocalHit K τ p) (d : ℝ) :
    FocalHit (reverseCone K d) (-τ) (d-p) where
  level := by simpa [reverseCone_curve] using! congrArg (fun q : ℝ => d-q) G.level
  lateral h := G.lateral (-h)
  vertical h := G.vertical (-h)
  lat_cont := G.lat_cont.comp_of_eq (continuousAt_neg (x := (0 : ℝ))) (by simp)
  vert_cont := G.vert_cont.comp_of_eq (continuousAt_neg (x := (0 : ℝ))) (by simp)
  exits := by simpa using! G.exits
  germ := by
    have pull : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
      simpa using! (continuousAt_neg (x := (0 : ℝ))).tendsto
    filter_upwards [pull.eventually G.germ] with h hh
    have tm : -(-τ+h) = τ+(-h) := by ring
    constructor
    · simpa [reverseCone_curve, tm] using! hh.1
    · simp only [reverseCone_curve, tm, hh.2]
      change -((-h)^3*G.vertical (-h)) = h^3*G.vertical (-h)
      ring

theorem FocalHit.reversed_vertical {K : AnalyticKnot} {τ p : ℝ}
    (G : FocalHit K τ p) (d : ℝ) : (G.reversed d).vertical 0 = G.vertical 0 := by
  simp [FocalHit.reversed]

theorem focal_interior_inversion_lower {K : AnalyticKnot}
    {xB xC xD α γ β δ : ℝ}
    (hB : 0<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α 0 xB) (C : LateralHit K γ xC xB)
    (B : FocalHit K β xB) (D : LateralHit K δ xD xB)
    (adverse : B.vertical 0<0) : HasTrefoilHexagon K := by
  have A' : LateralHit (reverseCone K xD) (-δ) 0 (xD-xB) := by
    simpa using! D.reversed xD
  have D' : LateralHit (reverseCone K xD) (-α) xD (xD-xB) := by
    simpa using! A.reversed xD
  apply reverseCone_trexagon (d := xD)
  exact focal_interior_inversion (by linarith) (by linarith) (by linarith)
    (neg_lt_neg bd) (neg_lt_neg cb) (neg_lt_neg ac) (by linarith)
    A' (B.reversed xD) (C.reversed xD) D'
    (by simpa only [FocalHit.reversed_vertical] using! adverse)

theorem focal_initial_endpoint_inversion {K : AnalyticKnot}
    {p xB xC xD α γ β δ : ℝ}
    (hB : p<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : FocalHit K α p) (C : LateralHit K γ xC p)
    (B : LateralHit K β xB p) (D : LateralHit K δ xD p) :
    HasTrefoilHexagon K := by
  have A' : LateralHit (reverseCone K xD) (-δ) 0 (xD-p) := by
    simpa using! D.reversed xD
  apply reverseCone_trexagon (d := xD)
  exact focal_endpoint_inversion (by linarith) (by linarith) (by linarith)
    (neg_lt_neg bd) (neg_lt_neg cb) (neg_lt_neg ac) (by linarith)
    A' (B.reversed xD) (C.reversed xD) (A.reversed xD)

end
end Trefoil.FocusCases
