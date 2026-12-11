import TrexagonCompat
import Trefoil.RulingNormalJet

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
open private dependent_velocity from Trefoil.ClassifiedLoss
open private triple_independent from Trefoil.TangentRulingJets
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

private theorem swap_normal (p q v : Space) : binormalForm p q v= -binormalForm q p v := by
  simp [binormalForm]; ring

theorem FullLineTracking.normal_coordinates (R : FullLineTracking K a t)
    (bend : rulingBend K R.endpoint a≠0) {d : ℝ} (nz : d≠0) :
    ∃ L : Space ≃L[ℝ] (Fin 3 → ℝ),
      L (K.curve t-K.curve a)=![1,0,0] ∧ L (deriv K.curve a)=![0,1,0] ∧
      L (deriv (deriv K.curve) a)=![0,0,d] := by
  let X := K.curve t-K.curve a
  let V := deriv K.curve a
  let W := deriv (deriv K.curve) a
  let v : Fin 3 → Space := ![X,V,d⁻¹ • W]
  have original : binormalForm X V W≠0 := by simpa only [rulingBend,rulingAxis,R.atAnchor] using! bend
  have det : binormalForm X V (d⁻¹ • W)≠0 := by rw [map_smul]; exact mul_ne_zero (inv_ne_zero nz) original
  have ind : LinearIndependent ℝ v := triple_independent det
  let B := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let L := B.equivFunL
  have bv : (B : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have coord (j k : Fin 3) : L (v j) k=if j=k then 1 else 0 := by
    rw [←bv]; change B.repr (B j) k=_; simp [Finsupp.single_apply]
  refine ⟨L,?_,?_,?_⟩
  · change L (v 0)=_; funext k; fin_cases k <;> simp [coord]
  · change L (v 1)=_; funext k; fin_cases k <;> simp [coord]
  · have back : W=d • v 2 := by change _=d • d⁻¹ • W; rw [smul_smul,mul_inv_cancel₀ nz,one_smul]
    change L W=_; rw [back,map_smul]; funext k; fin_cases k <;> simp [Pi.smul_apply,coord]

theorem FullLineTracking.focal_iff_velocity_zero (R : FullLineTracking K a t)
    (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    {c m : ℝ} (vel : deriv (rulingAxis K R.endpoint) a =
      c • deriv K.curve a+m • (K.curve t-K.curve a)) (x : ℝ) :
    FocalCoordinate K R.endpoint a x ↔ 1+c*x=0 := by
  let V := deriv K.curve a
  let X := K.curve t-K.curve a
  have endV : deriv R.endpoint a • deriv K.curve t=V+c • V+m • X := by
    rw [rulingAxis_velocity K R.analytic,R.atAnchor] at vel
    change _-V=c • V+m • X at vel
    rw [sub_eq_iff_eq_add] at vel; rw [vel]; abel
  have formula : lineVelocity K R.endpoint a x=(1+c*x) • V + (x*m) • X := by
    rw [lineVelocity,R.atAnchor,endV]
    change (1-x) • V + x • (V+c • V+m • X)=_
    module
  unfold FocalCoordinate
  rw [formula,R.atAnchor]
  constructor
  · rintro ⟨k,eq⟩
    let coeff : Fin 2 → ℝ := ![x*m-k,1+c*x]
    exact Fintype.linearIndependent_iff.mp ind coeff (by
      rw [Fin.sum_univ_two]; change (x*m-k) • X + (1+c*x) • V=0
      linear_combination (norm := module) eq) 1
  · intro zero; exact ⟨x*m,by rw [zero,zero_smul,zero_add]⟩

private theorem scalar_normal_jet {f d g h : ℝ → ℝ} {s u x : ℝ}
    (af : ∀ v, AnalyticAt ℝ f v) (ad : AnalyticAt ℝ d s)
    (ag : AnalyticAt ℝ g s) (ah : AnalyticAt ℝ h s)
    (base : g s=u) (frac : h s=x) (dz : d s=0) (slope : deriv d s=0) (fz : deriv f u=0)
    (eq : ∀ᶠ v in 𝓝 s, f (g v)=f v+h v*d v) :
    (deriv g s)^2*deriv (deriv f) u=deriv (deriv f) s+x*deriv (deriv d) s := by
  have incidence : (fun v => f (g v)) =ᶠ[𝓝 s] (fun v => f v+h v*d v) := eq
  have first : (fun v => deriv f (g v)*deriv g v) =ᶠ[𝓝 s]
      (fun v => deriv f v+(deriv h v*d v+h v*deriv d v)) := by
    filter_upwards [ag.eventually_analyticAt,ah.eventually_analyticAt,ad.eventually_analyticAt,
      incidence.eventuallyEq_nhds] with v gg hh dd equal
    have l := (af (g v)).differentiableAt.hasDerivAt.comp v gg.differentiableAt.hasDerivAt
    have r := (af v).differentiableAt.hasDerivAt.add (hh.differentiableAt.hasDerivAt.mul dd.differentiableAt.hasDerivAt)
    exact (l.congr_of_eventuallyEq equal.symm).unique r
  have left := ((af (g s)).deriv.differentiableAt.hasDerivAt.comp s ag.differentiableAt.hasDerivAt).mul
    ag.deriv.differentiableAt.hasDerivAt
  have right := (af s).deriv.differentiableAt.hasDerivAt.add
    ((ah.deriv.differentiableAt.hasDerivAt.mul ad.differentiableAt.hasDerivAt).add
    (ah.differentiableAt.hasDerivAt.mul ad.deriv.differentiableAt.hasDerivAt))
  have equal := (left.congr_of_eventuallyEq first.symm).unique right
  simp only [Function.comp_apply,base,frac,dz,slope,fz,mul_zero,zero_mul,add_zero,zero_add] at equal
  linear_combination equal

theorem TrackedHit.lateral_coordinate_jets {R : FullLineTracking K a t} {u x c m d : ℝ}
    (P : TrackedHit R u x) (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (rank : rulingDet K R.endpoint a=0) (vel : deriv (rulingAxis K R.endpoint) a =
      c • deriv K.curve a+m • (K.curve t-K.curve a)) (regular : ¬FocalCoordinate K R.endpoint a x)
    (L : Space ≃L[ℝ] (Fin 3 → ℝ)) (axis : L (K.curve t-K.curve a)=![1,0,0])
    (tangent : L (deriv K.curve a)=![0,1,0]) (bend : L (deriv (deriv K.curve) a)=![0,0,d]) :
    L (deriv K.curve u) 1≠0 ∧ L (deriv K.curve u) 2=0 ∧
      L (deriv (deriv K.curve) u) 2 = d*(L (deriv K.curve u) 1)^2/(1+c*x) := by
  let X := rulingAxis K R.endpoint
  let Z := (ContinuousLinearMap.proj (R:=ℝ) 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp L.toContinuousLinearMap
  let f (s : ℝ) := Z (K.curve s)
  let h (s : ℝ) := Z (X s)
  have xa : X a=K.curve t-K.curve a := by simp [X,rulingAxis,R.atAnchor]
  have an := rulingAxis_analytic K R.analytic
  have af (s : ℝ) : AnalyticAt ℝ f s := (Z.analyticAt _).comp (K.analytic s trivial)
  have ah : AnalyticAt ℝ h a := (Z.analyticAt _).comp an
  have df : deriv f=fun s => Z (deriv K.curve s) := by
    funext s; exact (Z.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).differentiableAt.hasDerivAt).deriv
  have ddf (s : ℝ) : deriv (deriv f) s=Z (deriv (deriv K.curve) s) := by
    rw [df]; exact (Z.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).deriv.differentiableAt.hasDerivAt).deriv
  have dh : deriv h =ᶠ[𝓝 a] fun s => Z (deriv X s) := by
    filter_upwards [an.eventually_analyticAt] with s ax
    exact (Z.hasFDerivAt.comp_hasDerivAt s ax.differentiableAt.hasDerivAt).deriv
  have ddh : deriv (deriv h) a=Z (deriv (deriv X) a) := by
    rw [dh.deriv_eq]; exact (Z.hasFDerivAt.comp_hasDerivAt a an.deriv.differentiableAt.hasDerivAt).deriv
  have acc := R.axis_acceleration_normal rank vel
  have relation : binormalForm (deriv K.curve a) (K.curve t-K.curve a)
      (deriv (deriv X) a-c • deriv (deriv K.curve) a)=0 := by
    rw [swap_normal,map_sub,map_smul,←xa]
    change -(binormalForm (X a) (deriv K.curve a) (deriv (deriv X) a)-
      c*binormalForm (X a) (deriv K.curve a) (deriv (deriv K.curve) a))=0
    rw [acc,sub_self,neg_zero]
  obtain ⟨p,q,plane⟩ := dependent_velocity ind relation
  have obs (v : Space) : Z v=L v 2 := rfl
  have za : Z (K.curve t-K.curve a)=0 := by rw [obs,axis]; rfl
  have zv : Z (deriv K.curve a)=0 := by rw [obs,tangent]; rfl
  have zw : Z (deriv (deriv K.curve) a)=d := by rw [obs,bend]; rfl
  have dd : Z (deriv (deriv X) a)=c*d := by
    have eq := congrArg Z plane
    simp only [map_sub,map_smul,map_add,za,zv,zw,smul_eq_mul,mul_zero,add_zero] at eq
    exact sub_eq_zero.mp eq
  have dg := (P.lateral regular).1
  have nz := mt (R.focal_iff_velocity_zero ind vel x).mpr regular
  have endV : deriv R.endpoint a • deriv K.curve t=deriv K.curve a+c • deriv K.curve a+m • (K.curve t-K.curve a) := by
    rw [rulingAxis_velocity K R.analytic,R.atAnchor,sub_eq_iff_eq_add] at vel
    rw [vel]; abel
  have v := P.velocity
  rw [lineVelocity,R.atAnchor,endV] at v
  have expression : deriv P.g a • deriv K.curve u =
      (1+c*x) • deriv K.curve a + (x*m+deriv P.h a) • (K.curve t-K.curve a) := by
    rw [v]; module
  have coords := congrArg L expression
  simp only [map_smul,map_add,axis,tangent] at coords
  have ys : deriv P.g a * L (deriv K.curve u) 1=1+c*x := by
    have atY := congrFun coords 1
    simpa [Pi.smul_apply,Pi.add_apply] using! atY
  have z0 : L (deriv K.curve u) 2=0 := by
    have atZ := congrFun coords 2
    have eq : deriv P.g a * L (deriv K.curve u) 2=0 := by simpa [Pi.smul_apply,Pi.add_apply] using! atZ
    exact (mul_eq_zero.mp eq).resolve_left dg
  have projected : ∀ᶠ s in 𝓝 a, f (P.g s)=f s+P.h s*h s := by
    filter_upwards [P.incidence] with s hit
    have form : K.curve (P.g s)=K.curve s+P.h s • X s := by rw [hit]; dsimp [X,rulingAxis,edge]; module
    simpa only [f,h,map_add,map_smul,smul_eq_mul] using! congrArg Z form
  have d0 : deriv h a=0 := by
    rw [dh.self_of_nhds]; change Z (deriv X a)=0
    rw [show deriv X a=_ from vel,map_add,map_smul,map_smul,zv,za]; simp
  have d2 := scalar_normal_jet af ah P.ag P.ah P.source P.location (by change Z (X a)=0; rw [xa,za]) d0
    (by rw [df]; exact z0) projected
  rw [ddf,ddf,ddh,dd,zw,obs] at d2
  refine ⟨fun z => nz (by rw [←ys,z,mul_zero]),z0,?_⟩
  apply (eq_div_iff nz).mpr
  have dy := congrArg (fun r : ℝ => r^2) ys
  change (deriv P.g a*L (deriv K.curve u) 1)^2=(1+c*x)^2 at dy
  have eq : (deriv P.g a)^2*(L (deriv (deriv K.curve) u) 2*(1+c*x)-d*(L (deriv K.curve u) 1)^2)=0 := by
    linear_combination (1+c*x)*d2-d*dy
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ dg))

end
end Trefoil.OneHole.Extraction
