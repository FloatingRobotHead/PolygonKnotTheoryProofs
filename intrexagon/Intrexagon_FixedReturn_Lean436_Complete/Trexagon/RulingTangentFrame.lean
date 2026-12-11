import TrexagonCompat
import Trefoil.Statement

namespace Trefoil.Nondevelopable
open Set
noncomputable section

theorem mixed_tangent_has_frame (K : AnalyticKnot) {a c b d x k : ℝ}
    (axis : Space)
    (atC : K.curve c-K.curve a=axis)
    (atB : K.curve b-K.curve a=x • axis)
    (atD : K.curve d-K.curve a=(1+2*k) • axis)
    (ind : LinearIndependent ℝ ![axis,deriv K.curve c,deriv K.curve b])
    {h α β : ℝ} (mixed : α*β<0)
    (tangent : deriv K.curve d=h • axis+α • deriv K.curve c+β • deriv K.curve b) :
    ∃ (J : Space ≃ᵃ[ℝ] Space) (wc wb wd : ℝ) (vC vB vD : Space),
      0<wc ∧ 0<wb ∧ J (K.curve a)=!₂[0,0,0] ∧ J (K.curve c)=!₂[1,0,0] ∧
      J (K.curve b)=!₂[x,0,0] ∧ J (K.curve d)=!₂[1+2*k,0,0] ∧
      HasDerivAt (J ∘ K.curve) vC c ∧ HasDerivAt (J ∘ K.curve) vB b ∧
      HasDerivAt (J ∘ K.curve) vD d ∧ wc*vC 1=1 ∧ vC 2=0 ∧ vB 1=0 ∧
      wb*vB 2=1 ∧ wd*vD 1=k ∧ wd*vD 2= -k := by
  have an : α ≠ 0 := left_ne_zero_of_mul mixed.ne
  let w := -(β/α)
  have wp : 0<w := by
    dsimp [w]
    apply neg_pos.mpr
    have neg : β*α<0 := by rwa [mul_comm]
    rcases mul_neg_iff.mp neg with h|h
    · exact div_neg_of_pos_of_neg h.1 h.2
    · exact div_neg_of_neg_of_pos h.1 h.2
  let axes : Fin 3 → Space := ![axis,deriv K.curve c,w • deriv K.curve b]
  have wi : LinearIndependent ℝ axes := by
    apply Fintype.linearIndependent_iff.mpr
    intro z eq i
    simp only [Fin.sum_univ_three] at eq
    change z 0 • axis + z 1 • deriv K.curve c + z 2 • (w • deriv K.curve b)=0 at eq
    rw [smul_smul] at eq
    have kill := Fintype.linearIndependent_iff.mp ind ![z 0,z 1,z 2*w]
      (by simpa only [Fin.sum_univ_three] using! eq)
    fin_cases i
    · exact kill 0
    · exact kill 1
    · exact (mul_eq_zero.mp (show z 2*w=0 from kill 2)).resolve_right wp.ne'
  let basis := basisOfLinearIndependentOfCardEqFinrank wi
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=axes := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let L : Space ≃ₗ[ℝ] Space := basis.equivFun.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv
  have coeff (i j : Fin 3) : (L (axes i)) j = if i=j then 1 else 0 := by
    rw [←bv]; change basis.repr (basis i) j = _
    simp [Finsupp.single_apply]
  have l0 : L axis = !₂[1,0,0] := by ext j; fin_cases j <;> exact coeff 0 _
  have l1 : L (deriv K.curve c) = !₂[0,1,0] := by ext j; fin_cases j <;> exact coeff 1 _
  have l2 : w • L (deriv K.curve b) = !₂[0,0,1] := by
    rw [←map_smul]; ext j; fin_cases j <;> exact coeff 2 _
  have bz (j : Fin 3) := congrArg (fun X : Space => X j) l2
  have by0 : L (deriv K.curve b) 1 = 0 :=
    (mul_eq_zero.mp (show w*(L (deriv K.curve b)) 1=0 from bz 1)).resolve_left wp.ne'
  have b1 : w*(L (deriv K.curve b)) 2=1 := bz 2
  let J := (AffineEquiv.vaddConst ℝ (-K.curve a)).trans L.toAffineEquiv
  have Jx (X : Space) : J X = L (X-K.curve a) := by change L (X+ -K.curve a)=_; rw [sub_eq_add_neg]
  have dh (t : ℝ) : HasDerivAt (J ∘ K.curve) (L (deriv K.curve t)) t :=
    L.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((K.analytic t trivial).differentiableAt.hasDerivAt.sub_const _)
  refine ⟨J,1,w,k/α,_,_,_,one_pos,wp,?_,?_,?_,?_,dh c,dh b,dh d,?_,?_,?_,?_,?_,?_⟩
  · rw [Jx,sub_self,map_zero]; ext j; fin_cases j <;> rfl
  · rw [Jx,atC,l0]
  · rw [Jx,atB,map_smul,l0]; ext j; fin_cases j <;> simp [PiLp.smul_apply]
  · rw [Jx,atD,map_smul,l0]; ext j; fin_cases j <;> simp [PiLp.smul_apply]
  · rw [l1]; simp
  · rw [l1]; rfl
  · exact by0
  · exact b1
  · rw [tangent,map_add,map_add,map_smul,map_smul,map_smul,l0,l1]
    simp [PiLp.smul_apply,PiLp.add_apply,by0,an]
  · rw [tangent,map_add,map_add,map_smul,map_smul,map_smul,l0,l1]
    simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    change k/α*(h*0+α*0+β*(L (deriv K.curve b)) 2)= -k
    have cancel : β= -α*w := by dsimp [w]; field_simp
    rw [cancel]; simp only [mul_zero,zero_add,neg_mul,mul_assoc,b1,mul_one,mul_neg,div_mul_cancel₀ _ an]

end
end Trefoil.Nondevelopable
