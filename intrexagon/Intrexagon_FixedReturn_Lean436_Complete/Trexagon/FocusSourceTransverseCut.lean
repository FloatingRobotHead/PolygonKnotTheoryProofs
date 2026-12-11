import TrexagonCompat
import FocusSourceGeometryScreen
import FocusTransverseCutFamily

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology
open private original_edge_screen from FocusOriginalCutFamily

noncomputable section
set_option maxHeartbeats 800000

theorem original_symmetric_cut_family_transverse (K : AnalyticKnot)
    (F : Space ≃L[ℝ] CutPoint) (anchor focus outer : ℝ) {b ε : ℝ}
    (hp : 0<originalScreenX K F anchor focus 0)
    (ahead : originalScreenX K F anchor focus 0<originalScreenX K F anchor outer 0)
    (focalY : (originalScreenY_analytic K F anchor focus 0).order=2)
    (hb : 0<b)
    (focalZ : Tendsto (fun s => originalScreenZ K F anchor focus s/s^3)
      (𝓝[≠] 0) (𝓝 b))
    (outerY : originalScreenY K F anchor outer 0=0)
    (transverse : deriv (originalScreenY K F anchor outer) 0≠0)
    (outerZ : (originalScreenZ_analytic K F anchor outer 0).order=2)
    (ep : 0<ε) :
    ∃ B>(0:ℝ), ∃ r>(0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ τ w : C(RegularizationStrength,ℝ),
        Continuous (fun δ => K.curve (outer+τ δ)) ∧
        ∀ δ : RegularizationStrength,
          |τ δ|<ε ∧ (k δ:ℝ)∈Ioo (0:ℝ) 1 ∧ w δ∈Ioo (0:ℝ) 1 ∧
          edge (regularizedOriginalPoint K F focus (-h) δ)
            (regularizedOriginalPoint K F focus h δ) (k δ)=
            edge (K.curve anchor) (K.curve (outer+τ δ)) (w δ) ∧
          |originalScreenZ K F anchor outer (τ δ)|≤B*h^4 ∧
          LinearIndependent ℝ ![deriv K.curve (outer+τ δ),
            regularizedOriginalPoint K F focus h δ-regularizedOriginalPoint K F focus (-h) δ,
            K.curve (outer+τ δ)-K.curve anchor] := by
  let x := originalScreenX K F anchor focus
  let y := originalScreenY K F anchor focus
  let z := originalScreenZ K F anchor focus
  let X := originalScreenX K F anchor outer
  let Y := originalScreenY K F anchor outer
  let Z := originalScreenZ K F anchor outer
  let m := x 0/2
  let M := (x 0+X 0)/2
  have mp : 0<m := half_pos hp
  have Mp : 0<M := by dsimp [M]; linarith
  have xlow : m<x 0 := half_lt_self hp
  have xhigh : x 0<M := by dsimp [M]; linarith
  have far : M<X 0 := by dsimp [M]; linarith
  have xlim := (originalScreenX_analytic K F anchor focus 0).continuousAt.tendsto
  have lower : ∀ᶠ s in 𝓝 (0:ℝ), m<x s := (tendsto_order.mp xlim).1 m xlow
  have upper : ∀ᶠ s in 𝓝 (0:ℝ), x s<M := (tendsto_order.mp xlim).2 M xhigh
  obtain ⟨C,Cp,ybound⟩ := quadratic_outer_height_bound
    (originalScreenY_analytic K F anchor focus 0) focalY
  have source : ∀ᶠ s in 𝓝 (0:ℝ), x s∈Icc m M ∧ |y s|≤C*s^2 := by
    filter_upwards [lower,upper,ybound] with s lo hi yy
    exact ⟨⟨lo.le,hi.le⟩,yy⟩
  obtain ⟨u,d,ψ,au,ad,⟨aψ,order⟩,u0,d0,pencil,_⟩ :=
    analytic_source_endpoint_pencil X Y Z (originalScreenX_analytic K F anchor outer 0)
      (originalScreenY_analytic K F anchor outer 0) (originalScreenZ_analytic K F anchor outer 0)
      (Mp.trans far).ne' outerY transverse outerZ
  have physicalPencil : outerPoint d ψ=ᶠ[𝓝 (0:ℝ)] fun θ =>
      F (K.curve (outer+u θ)-K.curve anchor) := by
    filter_upwards [pencil] with θ eq
    exact eq
  obtain ⟨r₀,r₀p,selection⟩ := symmetric_focal_cut_transverse x y z d ψ
    mp Mp Cp.le hb source focalZ ad (by rwa [d0]) aψ order
  have smallU : ∀ᶠ θ in 𝓝 (0:ℝ), |u θ|<ε :=
    au.continuousAt.tendsto.abs.eventually_lt_const (by simpa only [u0,abs_zero] using! ep)
  obtain ⟨D,Dp,ψbound⟩ := quadratic_outer_height_bound aψ order
  let M₁ := |d 0|+1
  have M₁p : 0<M₁ := by dsimp [M₁]; positivity
  have dbound : ∀ᶠ θ in 𝓝 (0:ℝ), |d θ|<M₁ :=
    ad.continuousAt.tendsto.abs.eventually_lt_const (by dsimp [M₁]; linarith)
  let B := M₁*D*(C/m)^2+1
  have Bp : 0<B := by dsimp [B]; positivity
  obtain ⟨ρ,ρp,window⟩ := Metric.mem_nhds_iff.mp
    (physicalPencil.eventuallyEq_nhds.and
      (smallU.and (au.eventually_analyticAt.and (dbound.and ψbound))))
  have smallH : ∀ᶠ h in 𝓝 (0:ℝ), C*h^2/m<ρ :=
    (show ContinuousAt (fun h : ℝ => C*h^2/m) 0 by fun_prop).tendsto.eventually_lt_const
      (by simpa using! ρp)
  obtain ⟨r₁,r₁p,sourceWindow⟩ := Metric.mem_nhds_iff.mp smallH
  refine ⟨B,Bp,min r₀ r₁,lt_min r₀p r₁p,?_⟩
  intro h hh
  obtain ⟨k,θ,w,_,all⟩ := selection h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
  have hsmall : C*h^2/m<ρ := sourceWindow (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh.1]
    exact hh.2.trans_le (min_le_right ..))
  have inρ (δ : RegularizationStrength) : θ δ∈Metric.ball (0:ℝ) ρ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (all δ).1.trans_lt hsmall
  have cu : Continuous (fun δ => u (θ δ)) := continuous_iff_continuousAt.mpr
    (fun δ => (window (inρ δ)).2.2.1.continuousAt.comp θ.continuous.continuousAt)
  let τ : C(RegularizationStrength,ℝ) := ⟨fun δ => u (θ δ),cu⟩
  refine ⟨k,τ,w,(K.analytic.contDiff (n:=1)).continuous.comp
    (continuous_const.add cu),?_⟩
  intro δ
  obtain ⟨_,ki,wi,contact,ind⟩ := all δ
  obtain ⟨localPencil,small,regular,db,ψb⟩ := window (inρ δ)
  have point : outerPoint d ψ (θ δ)=F (K.curve (outer+τ δ)-K.curve anchor) :=
    localPencil.self_of_nhds
  have sourceDerivative : HasDerivAt (fun q => K.curve (outer+q))
      (deriv K.curve (outer+τ δ)) (u (θ δ)) := by
    simpa only [Function.comp_def,one_smul] using!
      (K.analytic (outer+τ δ) trivial).differentiableAt.hasDerivAt.scomp (u (θ δ))
        ((hasDerivAt_id (u (θ δ))).const_add outer)
  have difference : F (regularizedOriginalPoint K F focus h δ-
      regularizedOriginalPoint K F focus (-h) δ)=sourceCut x y z h δ-sourceCut x y z (-h) δ := by
    have rearrange : regularizedOriginalPoint K F focus h δ-regularizedOriginalPoint K F focus (-h) δ=
        (regularizedOriginalPoint K F focus h δ-K.curve anchor)-
          (regularizedOriginalPoint K F focus (-h) δ-K.curve anchor) := by abel
    rw [rearrange,map_sub,regularizedOriginalPoint_screen,regularizedOriginalPoint_screen]
  have physicalIndependent := source_reparameterized_transversality F
    (fun q => K.curve (outer+q)) u d ψ (K.curve anchor)
    (regularizedOriginalPoint K F focus (-h) δ) (regularizedOriginalPoint K F focus h δ)
    regular.differentiableAt.hasDerivAt sourceDerivative localPencil (by rwa [difference])
  refine ⟨small,ki,wi,?_,?_,physicalIndependent⟩
  · have mapped : F (edge (regularizedOriginalPoint K F focus (-h) δ)
        (regularizedOriginalPoint K F focus h δ) (k δ)-K.curve anchor)=
        F (edge (K.curve anchor) (K.curve (outer+τ δ)) (w δ)-K.curve anchor) := by
      rw [original_edge_screen,regularizedOriginalPoint_screen,regularizedOriginalPoint_screen,
        original_edge_screen]
      simpa only [point,cutMix,sub_self,map_zero,smul_zero,zero_add] using! contact
    exact sub_left_inj.mp (F.injective mapped)
  · have eq : d (θ δ)*ψ (θ δ)=Z (τ δ) := congrArg (fun p : CutPoint => p.2.2) point
    have sq : (θ δ)^2≤(C*h^2/m)^2 := by
      simpa using! pow_le_pow_left₀ (abs_nonneg _) (all δ).1 2
    change |Z (τ δ)|≤B*h^4
    rw [←eq,abs_mul]
    calc |d (θ δ)| * |ψ (θ δ)|≤M₁*(D*(θ δ)^2) :=
          mul_le_mul db.le ψb (abs_nonneg _) M₁p.le
         _ ≤ M₁*(D*(C*h^2/m)^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq Dp.le) M₁p.le
         _ = (M₁*D*(C/m)^2)*h^4 := by ring
         _ ≤ B*h^4 := mul_le_mul_of_nonneg_right
          (by dsimp [B]; linarith) (pow_nonneg hh.1.le 4)

end
end Trefoil.MovingFocus
