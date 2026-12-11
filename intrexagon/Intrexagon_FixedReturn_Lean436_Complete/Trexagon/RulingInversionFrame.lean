import TrexagonCompat
import Trefoil.Statement

namespace Trefoil.Nondevelopable
open Set
noncomputable section

theorem same_sign_inversion_frame (K : AnalyticKnot) {a c b d p q : ℝ}
    (q0 : 0<q) (qp : q<p) (p1 : p<1)
    (C : K.curve c=edge (K.curve a) (K.curve d) p)
    (B : K.curve b=edge (K.curve a) (K.curve d) q)
    (U W : Space) (ind : LinearIndependent ℝ ![K.curve d-K.curve a,U,W])
    {lc lb ld vc vb vd : ℝ} (same : 0<lc*lb) (dn : ld ≠ 0)
    (dc : deriv K.curve c = vc • (K.curve d-K.curve a) + lc • (U+p • W))
    (db : deriv K.curve b = vb • (K.curve d-K.curve a) + lb • (U+q • W))
    (dd : deriv K.curve d = vd • (K.curve d-K.curve a) + ld • (U+W)) :
    ∃ (axis : Space) (x k h α β : ℝ),
      x ∈ Ioo 0 1 ∧ 0<k ∧ K.curve c-K.curve a=axis ∧ K.curve b-K.curve a=x • axis ∧
      K.curve d-K.curve a=(1+2*k) • axis ∧
      LinearIndependent ℝ ![axis,deriv K.curve c,deriv K.curve b] ∧ α*β<0 ∧
      deriv K.curve d=h • axis+α • deriv K.curve c+β • deriv K.curve b := by
  let X := K.curve d-K.curve a
  have pp := q0.trans qp
  have gap := sub_pos.mpr qp
  have cn := left_ne_zero_of_mul same.ne'
  have bn := right_ne_zero_of_mul same.ne'
  let α := ld*(1-q)/((p-q)*lc)
  let β := -(ld*(1-p))/((p-q)*lb)
  have al : α*lc = ld*(1-q)/(p-q) := by dsimp [α]; field_simp <;> ring
  have be : β*lb = -(ld*(1-p))/(p-q) := by dsimp [β]; field_simp <;> ring
  have mix : α*β<0 := by
    have eq : α*β= -(ld^2*(1-q)*(1-p))/((p-q)^2*(lc*lb)) := by
      dsimp [α,β]; field_simp [gap.ne',cn,bn] <;> ring
    rw [eq]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_ne_zero dn)
      (sub_pos.mpr (qp.trans p1))) (sub_pos.mpr p1))) (mul_pos (sq_pos_of_ne_zero gap.ne') same)
  have sumU : α*lc+β*lb=ld := by rw [al,be]; field_simp <;> ring
  have sumW : α*lc*p+β*lb*q=ld := by rw [al,be]; field_simp <;> ring
  have newInd : LinearIndependent ℝ ![p • X,deriv K.curve c,deriv K.curve b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro z eq i
    simp only [Fin.sum_univ_three] at eq
    change z 0 • (p • X)+z 1 • deriv K.curve c+z 2 • deriv K.curve b=0 at eq
    rw [dc,db] at eq
    have comb : (z 0*p+z 1*vc+z 2*vb) • X+
        (z 1*lc+z 2*lb) • U+(z 1*lc*p+z 2*lb*q) • W=0 := by
      calc _ = z 0 • (p • X)+z 1 • (vc • X+lc • (U+p • W))+z 2 • (vb • X+lb • (U+q • W)) := by module
           _ = 0 := eq
    have kill := Fintype.linearIndependent_iff.mp ind
      ![z 0*p+z 1*vc+z 2*vb,z 1*lc+z 2*lb,z 1*lc*p+z 2*lb*q]
      (by simpa only [Fin.sum_univ_three] using! comb)
    have e0 : z 0*p+z 1*vc+z 2*vb=0 := kill 0
    have e1 : z 1*lc+z 2*lb=0 := kill 1
    have e2 : z 1*lc*p+z 2*lb*q=0 := kill 2
    have e : (z 1*lc)*(p-q)=0 := by linear_combination e2-q*e1
    have zero1 := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right gap.ne')).resolve_right cn
    rw [zero1,zero_mul,zero_add] at e1
    have zero2 := (mul_eq_zero.mp e1).resolve_right bn
    simp only [zero1,zero2,zero_mul,add_zero] at e0
    have zero0 := (mul_eq_zero.mp e0).resolve_right pp.ne'
    fin_cases i <;> assumption
  let k := (1-p)/(2*p)
  have kp : 0<k := div_pos (sub_pos.mpr p1) (by positivity)
  refine ⟨p • X,q/p,k,(vd-α*vc-β*vb)/p,α,β,⟨div_pos q0 pp,(div_lt_one pp).mpr qp⟩,
    kp,?_,?_,?_,newInd,mix,?_⟩
  · rw [C]; dsimp [edge,X]; module
  · rw [B,←mul_smul,div_mul_cancel₀ _ pp.ne']; dsimp [edge,X]; module
  · rw [←mul_smul,show (1+2*k)*p=1 by dsimp [k]; field_simp [pp.ne'] <;> ring,one_smul]
  · change deriv K.curve d=_
    rw [dd,dc,db,←mul_smul,div_mul_cancel₀ _ pp.ne']
    change vd • X+ld • (U+W)=_
    calc _ = vd • X+(α*lc+β*lb) • U+(α*lc*p+β*lb*q) • W := by rw [sumU,sumW,smul_add]; abel
         _ = _ := by dsimp [X]; module

end
end Trefoil.Nondevelopable
