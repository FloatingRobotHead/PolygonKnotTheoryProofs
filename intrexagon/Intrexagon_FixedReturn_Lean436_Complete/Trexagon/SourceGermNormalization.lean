import TrexagonCompat
import FocusCasesSampling
import KnotAffineTransport

namespace Trefoil
open Set Filter Cone FocusCases
open scoped Topology
noncomputable section

noncomputable def longitudinalNormalization (p : ℝ) (hp : p≠0) : Space ≃ₗ[ℝ] Space where
  toFun x := !₂[x 0/p,x 1,p*x 2]
  invFun x := !₂[p*x 0,x 1,x 2/p]
  left_inv x := by ext j; fin_cases j <;> simp [hp] <;> field_simp
  right_inv x := by ext j; fin_cases j <;> simp [hp] <;> field_simp
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' r x := by ext j; fin_cases j <;> simp <;> ring

noncomputable def longitudinalFrame (p : ℝ) (hp : p≠0) : Space ≃ᵃ[ℝ] Space :=
  (longitudinalNormalization p hp).toAffineEquiv

theorem longitudinalFrame_axis (p : ℝ) (hp : p≠0) (x : ℝ) :
    longitudinalFrame p hp (toSpace (x,0,0))=toSpace (x/p,0,0) := by
  ext j
  fin_cases j <;> simp [longitudinalFrame,longitudinalNormalization,toSpace]

theorem affineKnot_trans (K : AnalyticKnot) (E F : Space ≃ᵃ[ℝ] Space) :
    affineKnot (affineKnot K E) F=affineKnot K (E.trans F) := by
  cases K
  rfl

namespace Cone.LateralHit

noncomputable def longitudinal_normalized {K : AnalyticKnot} {u x p : ℝ}
    (G : LateralHit K u x p) (scale : ℝ) (sn : scale≠0) :
    LateralHit (affineKnot K (longitudinalFrame scale sn)) u (x/scale) (p/scale) where
  level := by change K.curve u 0/scale=x/scale;rw [G.level]
  velocity := G.velocity
  height h := scale*G.height h
  vel_cont := G.vel_cont
  ht_cont := continuousAt_const.mul G.ht_cont
  transverse := G.transverse
  quadratic := by
    rw [G.quadratic,←sub_div]
    field_simp
    <;> ring
  germ := by
    filter_upwards [G.germ] with h hh
    constructor
    · exact hh.1
    · change scale*K.curve (u+h) 2=h^2*(scale*G.height h)
      rw [hh.2]
      ring

end Cone.LateralHit

namespace FocusCases.FocalHit

noncomputable def longitudinal_normalized {K : AnalyticKnot} {u p : ℝ}
    (G : FocalHit K u p) (scale : ℝ) (sn : scale≠0) :
    FocalHit (affineKnot K (longitudinalFrame scale sn)) u (p/scale) where
  level := by change K.curve u 0/scale=p/scale;rw [G.level]
  lateral := G.lateral
  vertical h := scale*G.vertical h
  lat_cont := G.lat_cont
  vert_cont := continuousAt_const.mul G.vert_cont
  exits := mul_ne_zero sn G.exits
  germ := by
    filter_upwards [G.germ] with h hh
    constructor
    · exact hh.1
    · change scale*K.curve (u+h) 2=h^3*(scale*G.vertical h)
      rw [hh.2]
      ring

end FocusCases.FocalHit
end
end Trefoil
