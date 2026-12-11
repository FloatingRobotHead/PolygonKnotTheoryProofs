import TrexagonCompat
import RulingInversionFrame
import RulingTangentFrame
import NondevelopableInversion

namespace Trefoil.Nondevelopable
open Set
noncomputable section

theorem trefoil_of_mixed_tangent (K : AnalyticKnot) {a c b d x k : ℝ}
    (ac : a<c) (cb : c<b) (bd : b<d) (span : d<a+1)
    (hx : x ∈ Ioo 0 1) (hk : 0<k) (axis : Space)
    (atC : K.curve c-K.curve a=axis)
    (atB : K.curve b-K.curve a=x • axis)
    (atD : K.curve d-K.curve a=(1+2*k) • axis)
    (ind : LinearIndependent ℝ ![axis,deriv K.curve c,deriv K.curve b])
    {h α β : ℝ} (mixed : α*β<0)
    (tangent : deriv K.curve d=h • axis+α • deriv K.curve c+β • deriv K.curve b) :
    HasTrefoilHexagon K := by
  obtain ⟨J,wc,wb,wd,vC,vB,vD,hc,hb,A,C,B,D,dc,db,dd,cy,cz,by',bz,dy,dz⟩ :=
    mixed_tangent_has_frame K axis atC atB atD ind mixed tangent
  exact trefoil_of_quadrant_frame K J ac cb bd span hx hk hc hb A C B D dc db dd cy cz by' bz dy dz

theorem same_sign_inversion_gives_hexagon (K : AnalyticKnot) {a c b d p q : ℝ}
    (ac : a<c) (cb : c<b) (bd : b<d) (span : d<a+1)
    (q0 : 0<q) (qp : q<p) (p1 : p<1)
    (C : K.curve c=edge (K.curve a) (K.curve d) p)
    (B : K.curve b=edge (K.curve a) (K.curve d) q)
    (U W : Space) (ind : LinearIndependent ℝ ![K.curve d-K.curve a,U,W])
    {lc lb ld vc vb vd : ℝ} (same : 0<lc*lb) (dn : ld ≠ 0)
    (dc : deriv K.curve c = vc • (K.curve d-K.curve a) + lc • (U+p • W))
    (db : deriv K.curve b = vb • (K.curve d-K.curve a) + lb • (U+q • W))
    (dd : deriv K.curve d = vd • (K.curve d-K.curve a) + ld • (U+W)) :
    HasTrefoilHexagon K := by
  obtain ⟨X,x,k,h,α,β,hx,hk,atC,atB,atD,ind',mixed,tan⟩ :=
    same_sign_inversion_frame K q0 qp p1 C B U W ind same dn dc db dd
  exact trefoil_of_mixed_tangent K ac cb bd span hx hk X atC atB atD ind' mixed tan

end
end Trefoil.Nondevelopable
