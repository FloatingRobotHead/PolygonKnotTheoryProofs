import TrexagonCompat
import StationaryConeSampling
import Trefoil.Planarity
import KnotAffineTransport

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

theorem lateralHit_of_derivatives (K : AnalyticKnot) (u x p : ℝ)
    (level : K.curve u 0=x) (offFocus : p-x≠0)
    (lateralZero : K.curve u 1=0) (heightZero : K.curve u 2=0)
    (transverse : deriv (fun s => K.curve s 1) u≠0)
    (heightTangent : deriv (fun s => K.curve s 2) u=0)
    (heightCurvature : deriv (deriv (fun s => K.curve s 2)) u=
      2*(deriv (fun s => K.curve s 1) u)^2/(p-x)) :
    Nonempty (LateralHit K u x p) := by
  let y := fun s => K.curve s 1
  let z := fun s => K.curve s 2
  have yOrder : (K.coordAt 1 u).order=1 := by
    apply order_of_first_derivative_term (K.coordAt 1 u) (n:=1)
    · intro j hj
      have eq : j=0 := by omega
      subst j
      exact lateralZero
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using! transverse
  have zSecond : deriv (deriv z) u≠0 := by
    rw [show deriv (deriv z) u=2*(deriv y u)^2/(p-x) from heightCurvature]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 transverse)) offFocus
  have zOrder : (K.coordAt 2 u).order=2 := by
    apply order_of_first_derivative_term (K.coordAt 2 u) (n:=2)
    · intro j hj
      interval_cases j
      · exact heightZero
      · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using! heightTangent
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using! zSecond
  obtain ⟨v,av,vn,yFactor⟩ := (K.coordAt 1 u).order_eq_nat_iff.mp yOrder
  obtain ⟨h,ah,_,zFactor⟩ := (K.coordAt 2 u).order_eq_nat_iff.mp zOrder
  have yEq : y=ᶠ[𝓝 u] fun s => (s-u)*v s := by
    simpa only [y,pow_one,smul_eq_mul] using! yFactor
  have zEq : z=ᶠ[𝓝 u] fun s => (s-u)^2*h s := by
    simpa only [z,smul_eq_mul] using! zFactor
  have vValue : v u=deriv y u := by
    have d := (((hasDerivAt_id u).sub_const u).mul av.differentiableAt.hasDerivAt)
    have d0 : HasDerivAt (fun s => (s-u)*v s) (v u) u := by
      simpa using! d
    exact (d0.congr_of_eventuallyEq yEq).deriv.symm
  have firstZ : deriv z=ᶠ[𝓝 u] fun s =>
      2*(s-u)*h s+(s-u)^2*deriv h s := by
    filter_upwards [ah.eventually_analyticAt,zEq.eventuallyEq_nhds] with s hs same
    rw [same.deriv_eq]
    have df := ((((hasDerivAt_id s).sub_const u).pow 2).mul hs.differentiableAt.hasDerivAt).deriv
    simpa only [id_eq,show (2:ℕ)-1=1 by norm_num,pow_one,Nat.cast_ofNat,mul_one] using! df
  have hValue : 2*h u=deriv (deriv z) u := by
    have derivative := (((((hasDerivAt_id u).sub_const u).const_mul 2).mul
      ah.differentiableAt.hasDerivAt).add
      ((((hasDerivAt_id u).sub_const u).pow 2).mul ah.deriv.differentiableAt.hasDerivAt))
    have d0 : HasDerivAt (fun s => 2*(s-u)*h s+(s-u)^2*deriv h s) (2*h u) u := by
      simpa using! derivative
    exact (d0.congr_of_eventuallyEq firstZ).deriv.symm
  have quadratic : h u=(v u)^2/(p-x) := by
    rw [vValue]
    change 2*h u=deriv (deriv (fun s => K.curve s 2)) u at hValue
    rw [heightCurvature] at hValue
    dsimp [y]
    rw [mul_div_assoc] at hValue
    linarith
  have shift : Tendsto (fun s : ℝ => u+s) (𝓝 0) (𝓝 u) := by
    simpa using! (continuous_const.add continuous_id).tendsto (0:ℝ)
  refine ⟨⟨level,fun s => v (u+s),fun s => h (u+s),
    av.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero u),
    ah.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero u),
    by simpa using! vn,by simpa using! quadratic,?_⟩⟩
  filter_upwards [shift.eventually yEq,shift.eventually zEq] with s ys zs
  exact ⟨by simpa only [y,add_sub_cancel_left] using! ys,
    by simpa only [z,add_sub_cancel_left] using! zs⟩

end
end Trefoil.Cone

namespace Trefoil
open Set Filter
open scoped Topology
noncomputable section

noncomputable def focalNormalLinear : (Fin 3 → ℝ) ≃ₗ[ℝ] Space where
  toFun v := !₂[v 0,v 1,-2*v 2]
  invFun x := ![x 0,x 1,-x 2/2]
  left_inv v := by ext j; fin_cases j <;> simp <;> ring
  right_inv x := by ext j; fin_cases j <;> simp <;> ring
  map_add' v w := by ext j; fin_cases j <;> simp <;> ring
  map_smul' r v := by ext j; fin_cases j <;> simp <;> ring

noncomputable def focalNormalFrame (F : Space ≃L[ℝ] (Fin 3 → ℝ)) (O : Space) :
    Space ≃ᵃ[ℝ] Space :=
  (AffineEquiv.constVAdd ℝ Space (-O)).trans
    (F.toLinearEquiv.trans focalNormalLinear).toAffineEquiv

theorem focalNormalFrame_apply (F : Space ≃L[ℝ] (Fin 3 → ℝ)) (O x : Space) :
    focalNormalFrame F O x= !₂[F (x-O) 0,F (x-O) 1,-2*F (x-O) 2] := by
  change focalNormalLinear (F (-O+x))=_
  rw [show -O+x=x-O by abel]
  rfl

theorem focalNormalFrame_derivatives (K : AnalyticKnot)
    (F : Space ≃L[ℝ] (Fin 3 → ℝ)) (O : Space) :
    deriv (affineKnot K (focalNormalFrame F O)).curve=
      (fun s => focalNormalLinear (F (deriv K.curve s))) ∧
    deriv (deriv (affineKnot K (focalNormalFrame F O)).curve)=
      fun s => focalNormalLinear (F (deriv (deriv K.curve) s)) := by
  let L := (F.toLinearEquiv.trans focalNormalLinear).toContinuousLinearEquiv
  have first : deriv (affineKnot K (focalNormalFrame F O)).curve=
      fun s => L (deriv K.curve s) := by
    funext s
    have d := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const O)
    have same : (affineKnot K (focalNormalFrame F O)).curve=
        fun u => L (K.curve u-O) := by
      funext u
      exact focalNormalFrame_apply F O (K.curve u)
    rw [same]
    exact d.deriv
  refine ⟨first,?_⟩
  rw [first]
  funext s
  exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (K.analytic s trivial).deriv.differentiableAt.hasDerivAt).deriv

theorem lateralHit_in_focal_frame (K : AnalyticKnot)
    (F : Space ≃L[ℝ] (Fin 3 → ℝ)) (O : Space) (u x p : ℝ)
    (point : F (K.curve u-O)=![x,0,0]) (xn : x-p≠0)
    (lateral : F (deriv K.curve u) 1≠0)
    (normal : F (deriv K.curve u) 2=0)
    (curvature : F (deriv (deriv K.curve) u) 2=(F (deriv K.curve u) 1)^2/(x-p)) :
    Nonempty (Cone.LateralHit (affineKnot K (focalNormalFrame F O)) u x p) := by
  let J := affineKnot K (focalNormalFrame F O)
  have coord (j : Fin 3) : deriv (fun s => J.curve s j)=fun s => deriv J.curve s j := by
    funext s
    exact ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j).hasFDerivAt.comp_hasDerivAt s
      (J.analytic s trivial).differentiableAt.hasDerivAt).deriv
  have second (j : Fin 3) : deriv (deriv (fun s => J.curve s j)) u=
      deriv (deriv J.curve) u j := by
    rw [coord]
    exact ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j).hasFDerivAt.comp_hasDerivAt u
      (J.analytic u trivial).deriv.differentiableAt.hasDerivAt).deriv
  have once := (focalNormalFrame_derivatives K F O).1
  have twice := (focalNormalFrame_derivatives K F O).2
  have pointJ : J.curve u= !₂[x,0,0] := by
    change focalNormalFrame F O (K.curve u)=_
    rw [focalNormalFrame_apply]
    simp only [point]
    ext j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  apply Cone.lateralHit_of_derivatives J u x p
  · exact congrArg (fun X : Space => X 0) pointJ
  · exact sub_ne_zero.mpr (sub_ne_zero.mp xn).symm
  · exact congrArg (fun X : Space => X 1) pointJ
  · exact congrArg (fun X : Space => X 2) pointJ
  · rw [coord]
    change deriv (affineKnot K (focalNormalFrame F O)).curve u 1≠0
    rw [once]
    exact lateral
  · rw [coord]
    change deriv (affineKnot K (focalNormalFrame F O)).curve u 2=0
    rw [once]
    change -2*F (deriv K.curve u) 2=0
    rw [normal,mul_zero]
  · rw [second,coord]
    change deriv (deriv (affineKnot K (focalNormalFrame F O)).curve) u 2=
      2*(deriv (affineKnot K (focalNormalFrame F O)).curve u 1)^2/(p-x)
    rw [twice,once]
    change -2*F (deriv (deriv K.curve) u) 2=2*(F (deriv K.curve u) 1)^2/(p-x)
    rw [curvature]
    have neg : p-x= -(x-p) := by ring
    rw [neg,div_neg]
    ring

end
end Trefoil
