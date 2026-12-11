import TrexagonCompat
import StationaryConeSampling
import KnotAffineTransport
import ReversePrivateProtection

namespace Trefoil.Cone
open Set Filter OneHole.Extraction EndpointBall
open scoped Topology
noncomputable section

private noncomputable def flipLinear : Space ≃ₗ[ℝ] Space where
  toFun v := !₂[-v 0, v 1, -v 2]
  invFun v := !₂[-v 0, v 1, -v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp

noncomputable def axisFlip (d : ℝ) : Space ≃ᵃ[ℝ] Space where
  toFun v := !₂[d-v 0, v 1, -v 2]
  invFun v := !₂[d-v 0, v 1, -v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  linear := flipLinear
  map_vadd' v w := by
    ext i
    fin_cases i <;> simp [flipLinear] <;> ring

noncomputable def reverseCone (K : AnalyticKnot) (d : ℝ) : AnalyticKnot :=
  reverseSource (affineKnot K (axisFlip d))

theorem reverseCone_curve (K : AnalyticKnot) (d u : ℝ) :
    (reverseCone K d).curve u =
      !₂[d-K.curve (-u) 0, K.curve (-u) 1, -K.curve (-u) 2] := rfl

theorem reverseCone_trexagon {K : AnalyticKnot} {d : ℝ}
    (h : HasTrefoilHexagon (reverseCone K d)) : HasTrefoilHexagon K :=
  (hasTrefoilHexagon_affine_iff K (axisFlip d)).mp (trexagon_of_reversed_source h)

noncomputable def LateralHit.reversed {K : AnalyticKnot} {τ x p : ℝ}
    (G : LateralHit K τ x p) (d : ℝ) :
    LateralHit (reverseCone K d) (-τ) (d-x) (d-p) where
  level := by simpa [reverseCone_curve] using! congrArg (fun q : ℝ => d-q) G.level
  velocity h := -G.velocity (-h)
  height h := -G.height (-h)
  vel_cont := (G.vel_cont.comp_of_eq (continuousAt_neg (x := (0 : ℝ))) (by simp)).neg
  ht_cont := (G.ht_cont.comp_of_eq (continuousAt_neg (x := (0 : ℝ))) (by simp)).neg
  transverse := by simpa using! G.transverse
  quadratic := by
    simp only [neg_zero, neg_sq, G.quadratic]
    rw [show (d-p)-(d-x)=-(p-x) by ring, div_neg]
  germ := by
    have pull : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
      simpa using! (continuousAt_neg (x := (0 : ℝ))).tendsto
    filter_upwards [pull.eventually G.germ] with h hh
    have tm : -(-τ+h) = τ+(-h) := by ring
    constructor
    · simpa [reverseCone_curve, tm, mul_neg, neg_mul] using! hh.1
    · simp only [reverseCone_curve, tm, hh.2]
      simp

noncomputable def ApexHit.reversed {K : AnalyticKnot} {τ p : ℝ}
    (G : ApexHit K τ p) (d : ℝ) :
    ApexHit (reverseCone K d) (-τ) (d-p) where
  level := by simpa [reverseCone_curve] using! congrArg (fun q : ℝ => d-q) G.level
  lateral h := -G.lateral (-h)
  vertical h := G.vertical (-h)
  lat_cont := (G.lat_cont.comp_of_eq (continuousAt_neg (x := (0 : ℝ))) (by simp)).neg
  vert_cont := G.vert_cont.comp_of_eq (continuousAt_neg (x := (0 : ℝ))) (by simp)
  exits := by simpa using! G.exits
  germ := by
    have pull : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
      simpa using! (continuousAt_neg (x := (0 : ℝ))).tendsto
    filter_upwards [pull.eventually G.germ] with h hh
    have tm : -(-τ+h) = τ+(-h) := by ring
    constructor
    · simpa [reverseCone_curve, tm, mul_neg, neg_mul] using! hh.1
    · simp only [reverseCone_curve, tm, hh.2]
      simp

theorem ApexHit.reversed_vertical {K : AnalyticKnot} {τ p : ℝ}
    (G : ApexHit K τ p) (d : ℝ) : (G.reversed d).vertical 0 = G.vertical 0 := by
  simp [ApexHit.reversed]

end
end Trefoil.Cone
