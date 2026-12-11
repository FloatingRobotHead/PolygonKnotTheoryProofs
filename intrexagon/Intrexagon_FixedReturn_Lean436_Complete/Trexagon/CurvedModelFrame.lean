import TrexagonCompat
import CurvedModelCoordinates
import SideCanonicalModel

namespace Trefoil.OneHole.Extraction.CurvedModel
open Set SideDiagram
noncomputable section

abbrev normalizedVertices {A E L R F B : Space} (g : Chamber A E L R F B) : Fin 6 → Space :=
  ![!₂[0,0,0], !₂[g.s/(1-g.r+g.s+g.t),g.t/(1-g.r+g.s+g.t),1/(1-g.r+g.s+g.t)],
    !₂[-g.q/(1+g.l-g.q+g.u),g.u/(1+g.l-g.q+g.u),1/(1+g.l-g.q+g.u)],
    !₂[1,0,0], !₂[0,1,0], !₂[0,0,1]]

theorem chamber_frame {A E L R F B : Space} (g : Chamber A E L R F B)
    (ind : LinearIndependent ℝ ![A-B,R-B,F-B]) :
    ∃ T : Space ≃ᵃ[ℝ] Space,
       T ∘ normalizedVertices g = (![A,E,L,R,F,B] : Fin 6 → Space) := by
  have independent : LinearIndependent ℝ ![R-A,F-A,B-A] := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq i
    simp only [Fin.sum_univ_three] at eq
    change c 0 • (R-A)+c 1 • (F-A)+c 2 • (B-A)=0 at eq
    have sum : (-(c 0+c 1+c 2)) • (A-B) + c 0 • (R-B) + c 1 • (F-B)=0 := by
      calc _ = _ := by module
           _ = 0 := eq
    have z := Fintype.linearIndependent_iff.mp ind ![-(c 0+c 1+c 2),c 0,c 1]
      (by simpa [Fin.sum_univ_three] using! sum)
    have z0 : c 0=0 := z 1
    have z1 : c 1=0 := z 2
    have z2 : -(c 0 + c 1 + c 2)=0 := z 0
    have z2' : c 2=0 := by simpa [z0,z1] using! z2
    fin_cases i <;> assumption
  let M := basisOfLinearIndependentOfCardEqFinrank independent
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (M : Fin 3 → Space)=![R-A,F-A,B-A] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let T := (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearEquiv.trans
    M.equivFun.symm).toAffineEquiv).trans (AffineEquiv.vaddConst ℝ A)
  have map (x y z : ℝ) : T !₂[x,y,z]=x • (R-A)+y • (F-A)+z • (B-A)+A := by
    change M.equivFun.symm ![x,y,z]+A=_
    rw [M.equivFun_symm_apply,Fin.sum_univ_three]
    change _ • ((M : Fin 3 → Space) 0)+_ • ((M : Fin 3 → Space) 1)+_ • ((M : Fin 3 → Space) 2)+A=_
    rw [bv]; rfl
  refine ⟨T,?_⟩
  funext i
  fin_cases i
  · change T !₂[0,0,0]=A
    rw [map]; simp
  · change T !₂[g.s/(1-g.r+g.s+g.t),g.t/(1-g.r+g.s+g.t),1/(1-g.r+g.s+g.t)]=E
    rw [map]
    apply smul_right_injective Space g.esum.ne'
    simp only [smul_add,smul_sub,smul_smul]
    rw [mul_div_cancel₀ _ g.esum.ne',mul_div_cancel₀ _ g.esum.ne',
      mul_one_div_cancel g.esum.ne',one_smul,g.ecoord]
    module
  · change T !₂[-g.q/(1+g.l-g.q+g.u),g.u/(1+g.l-g.q+g.u),1/(1+g.l-g.q+g.u)]=L
    rw [map]
    apply smul_right_injective Space g.lsum.ne'
    simp only [smul_add,smul_sub,smul_smul]
    rw [mul_div_cancel₀ _ g.lsum.ne',mul_div_cancel₀ _ g.lsum.ne',
      mul_one_div_cancel g.lsum.ne',one_smul,g.lcoord]
    module
  · change T !₂[1,0,0]=R
    rw [map]; simp
  · change T !₂[0,1,0]=F
    rw [map]; simp
  · change T !₂[0,0,1]=B
    rw [map]; simp

private abbrev W := standardVertices

noncomputable def standardChamber : Chamber (W 1) (W 2) (W 3) (W 4) (W 5) (W 0) := by
  refine ⟨12/5,7/5,16/5,4/17,19/17,16/17,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  all_goals ext j; fin_cases j
  · change ((1:ℝ)-12/5+7/5+16/5)*(1/2)=(-(12/5))*(1/4)+(7/5)*(0)+(16/5)*(1)+(-1)
    norm_num
  · change ((1:ℝ)-12/5+7/5+16/5)*(1/4)=(-(12/5))*(1/4)+(7/5)*(1)+(16/5)*(0)+(0)
    norm_num
  · change ((1:ℝ)-12/5+7/5+16/5)*(-1)=(-(12/5))*(1)+(7/5)*(0)+(16/5)*(-(1/4))+(0)
    norm_num
  · change ((1:ℝ)+4/17-19/17+16/17)*(0)=(4/17)*(1/4)+(-(19/17))*(0)+(16/17)*(1)+(-1)
    norm_num
  · change ((1:ℝ)+4/17-19/17+16/17)*(-1)=(4/17)*(1/4)+(-(19/17))*(1)+(16/17)*(0)+(0)
    norm_num
  · change ((1:ℝ)+4/17-19/17+16/17)*(0)=(4/17)*(1)+(-(19/17))*(0)+(16/17)*(-(1/4))+(0)
    norm_num

theorem standardFrame_independent :
    LinearIndependent ℝ ![W 1-W 0,W 4-W 0,W 5-W 0] := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  simp only [Fin.sum_univ_three] at eq
  have xyz (j : Fin 3) := congrArg (fun x : Space => x j) eq
  have e0 := xyz 0
  have e1 := xyz 1
  have e2 := xyz 2
  change c 0*((1/4)-(-1))+c 1*((0)-(-1))+c 2*((1)-(-1)) = 0 at e0
  change c 0*((1/4)-(0))+c 1*((1)-(0))+c 2*((0)-(0)) = 0 at e1
  change c 0*((1)-(0))+c 1*((0)-(0))+c 2*((-(1/4))-(0)) = 0 at e2
  fin_cases i
  · change c 0=0
    linarith only [e0,e1,e2]
  · change c 1=0
    linarith only [e0,e1,e2]
  · change c 2=0
    linarith only [e0,e1,e2]

end
end Trefoil.OneHole.Extraction.CurvedModel
