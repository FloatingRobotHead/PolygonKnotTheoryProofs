import TrexagonCompat
import StationaryConeSampling
import DevelopableHeight

namespace Trefoil.Cone
open Set Filter
open scoped Topology

noncomputable section

private def firstFactor (f : ℝ → ℝ) (τ v : ℝ) :=
  Function.update (fun h => f (τ+h)/h) 0 v

private theorem firstFactor_cont {f : ℝ → ℝ} {τ v : ℝ}
    (zero : f τ=0) (diff : HasDerivAt f v τ) :
    ContinuousAt (firstFactor f τ v) 0 := by
  apply continuousAt_update_same.mpr
  simpa only [zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using! diff.tendsto_slope_zero

private theorem firstFactor_value (f : ℝ → ℝ) (τ v : ℝ) : firstFactor f τ v 0=v :=
  Function.update_self ..

private theorem firstFactor_eq {f : ℝ → ℝ} {τ : ℝ} (zero : f τ=0) (v h : ℝ) :
    f (τ+h) = h * firstFactor f τ v h := by
  by_cases e : h=0
  · simp [e,zero]
  · simp [firstFactor,Function.update_of_ne e,e]; field_simp

def lateralHit_of_cone_equation (K : AnalyticKnot) (τ x p v : ℝ)
    (atX : K.curve τ 0=x) (atY : K.curve τ 1=0) (off : p ≠ x)
    (slope : HasDerivAt (fun t => K.curve t 1) v τ) (nonzero : v ≠ 0)
    (H : ℝ → ℝ) (cont : ContinuousAt H 0) (norm : H 0=1)
    (eqn : ∀ᶠ h : ℝ in 𝓝 0,
      let w := K.curve (τ+h)
      w 2=(w 1)^2*H (w 1/(w 0-p))/(p-w 0)) : LateralHit K τ x p := by
  let V := firstFactor (fun t => K.curve t 1) τ v
  let X (h : ℝ) := K.curve (τ+h) 0
  let Y (h : ℝ) := K.curve (τ+h) 1
  have v0 : V 0=v := firstFactor_value ..
  have vc : ContinuousAt V 0 := firstFactor_cont atY slope
  have xc : ContinuousAt X 0 := by
    exact ((K.coordAt 0 τ).continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero _))
  have yc : ContinuousAt Y 0 :=
    slope.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero _)
  have x0 : X 0=x := by simpa [X] using! atX
  have y0 : Y 0=0 := by simpa [Y] using! atY
  have d0 : X 0-p ≠ 0 := by rw [x0]; exact sub_ne_zero.mpr off.symm
  have hcont : ContinuousAt (fun h => H (Y h/(X h-p))) 0 :=
    cont.comp_of_eq (yc.div (xc.sub continuousAt_const) d0) (by rw [y0,zero_div])
  refine ⟨atX,V,fun h => (V h)^2*H (Y h/(X h-p))/(p-X h),vc,
    ((vc.pow 2).mul hcont).div (continuousAt_const.sub xc) (by change p-X 0 ≠ 0; rw [x0]; exact sub_ne_zero.mpr off),
    v0 ▸ nonzero,?_,?_⟩
  · change V 0^2*H (Y 0/(X 0-p))/(p-X 0)=_
    rw [y0,zero_div,norm,mul_one,x0]
  · filter_upwards [eqn] with h eq
    have first := firstFactor_eq (f := fun t => K.curve t 1) (τ := τ) atY v h
    refine ⟨first,?_⟩
    change K.curve (τ+h) 2=h^2*(V h^2*H (Y h/(X h-p))/(p-X h))
    change K.curve (τ+h) 2=(K.curve (τ+h) 1)^2*H (Y h/(X h-p))/(p-X h) at eq
    rw [eq]
    change K.curve (τ+h) 1=h*V h at first
    rw [first]; ring

def apexHit_of_vertical_derivative (K : AnalyticKnot) (τ p v : ℝ)
    (atX : K.curve τ 0=p) (atY : K.curve τ 1=0) (atZ : K.curve τ 2=0)
    (slope : HasDerivAt (fun t => K.curve t 2) v τ) (nonzero : v ≠ 0) :
    ApexHit K τ p := by
  let u := deriv (fun t => K.curve t 1) τ
  have dy : HasDerivAt (fun t => K.curve t 1) u τ :=
    (K.coordAt 1 τ).differentiableAt.hasDerivAt
  exact ⟨atX,firstFactor _ τ u,firstFactor _ τ v,firstFactor_cont atY dy,
    firstFactor_cont atZ slope,(firstFactor_value ..).symm ▸ nonzero,
    .of_forall fun h => ⟨firstFactor_eq (f := fun t => K.curve t 1) (τ := τ) atY u h,firstFactor_eq (f := fun t => K.curve t 2) (τ := τ) atZ v h⟩⟩

end
end Trefoil.Cone
