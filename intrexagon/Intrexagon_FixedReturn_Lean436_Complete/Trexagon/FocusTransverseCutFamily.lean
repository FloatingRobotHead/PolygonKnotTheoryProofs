import TrexagonCompat
import FocusCutDerivative
import FocusCutTransversality
import FocusEndpointPencil

noncomputable section
namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology
open private cutLinear_bounds from FocusCutContinuation

theorem symmetric_focal_cut_transverse (x y z d ψ : ℝ → ℝ) {m M C b : ℝ}
    (hm : 0<m) (hM : 0<M) (hC : 0≤C) (hb : 0<b)
    (source : ∀ᶠ s in 𝓝 (0:ℝ), x s∈Icc m M ∧ |y s|≤C*s^2)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b))
    (ad : AnalyticAt ℝ d 0) (far0 : M<d 0)
    (aψ : AnalyticAt ℝ ψ 0) (order : aψ.order=2) :
    ∃ r>0, ∀ h∈Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ θ w : C(RegularizationStrength,ℝ),
        Continuous (fun δ => outerPoint d ψ (θ δ)) ∧
        ∀ δ : RegularizationStrength,
          |θ δ|≤C*h^2/m ∧ (k δ:ℝ)∈Ioo (0:ℝ) 1 ∧ w δ∈Ioo (0:ℝ) 1 ∧
          cutMix (sourceCut x y z (-h) δ) (sourceCut x y z h δ) (k δ)=
            w δ • outerPoint d ψ (θ δ) ∧
          LinearIndependent ℝ ![deriv (outerPoint d ψ) (θ δ),
            sourceCut x y z h δ-sourceCut x y z (-h) δ,outerPoint d ψ (θ δ)] := by
  obtain ⟨r₀,r₀p,family⟩ := symmetric_focal_cut_continuous x y z d ψ
    hm hM hC hb source jet ad far0 aψ order
  obtain ⟨r₁,r₁p,slope⟩ := symmetric_focal_residual_deriv_positive x y z ψ
    hm hM hC hb source jet aψ order
  have nonzero : ∀ᶠ θ in 𝓝 (0:ℝ), d θ≠0 :=
    ad.continuousAt.eventually_ne (hM.trans far0).ne'
  have regular : ∀ᶠ θ in 𝓝 (0:ℝ),
      DifferentiableAt ℝ d θ ∧ DifferentiableAt ℝ ψ θ ∧ d θ≠0 := by
    filter_upwards [ad.eventually_analyticAt,aψ.eventually_analyticAt,nonzero] with θ dd dp dn
    exact ⟨dd.differentiableAt,dp.differentiableAt,dn⟩
  obtain ⟨η,ηp,pencil⟩ := Metric.mem_nhds_iff.mp regular
  have small : ∀ᶠ h in 𝓝 (0:ℝ), C*h^2/m<η :=
    (show ContinuousAt (fun h : ℝ => C*h^2/m) 0 by fun_prop).tendsto.eventually_lt_const
      (by simpa using! ηp)
  obtain ⟨r₂,r₂p,window⟩ := Metric.mem_nhds_iff.mp (source.and small)
  refine ⟨min r₀ (min r₁ r₂),lt_min r₀p (lt_min r₁p r₂p),?_⟩
  intro h hh
  have h₀ : h<r₀ := hh.2.trans_le (min_le_left ..)
  have h₁ : h<r₁ := hh.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have h₂ : h<r₂ := hh.2.trans_le ((min_le_right ..).trans (min_le_right ..))
  have near : |h|<r₂ := by simpa only [abs_of_pos hh.1] using! h₂
  have pos := window (show h∈Metric.ball (0:ℝ) r₂ by simpa [Metric.mem_ball,Real.dist_eq] using! near)
  have neg := window (show -h∈Metric.ball (0:ℝ) r₂ by simpa [Metric.mem_ball,Real.dist_eq] using! near)
  obtain ⟨k,θ,w,continuous,all⟩ := family h ⟨hh.1,h₀⟩
  refine ⟨k,θ,w,continuous,?_⟩
  intro δ
  obtain ⟨thetaBound,ki,wi,contact,_⟩ := all δ
  have θnear : θ δ∈Metric.ball (0:ℝ) η := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact thetaBound.trans_lt pos.2
  obtain ⟨dd,dp,dn⟩ := pencil θnear
  have xp : 0<cutLinear (x (-h)) (x h) (k δ) :=
    hm.trans_le (cutLinear_bounds neg.1.1 pos.1.1 (k δ).2).1
  refine ⟨thetaBound,ki,wi,contact,?_⟩
  have hit : cutMix (x (-h),y (-h),z (-h)-(δ:ℝ)*h)
      (x h,y h,z h+(δ:ℝ)*h) (k δ)=w δ • outerPoint d ψ (θ δ) := by
    simpa only [sourceCut,mul_neg,sub_eq_add_neg] using! contact
  simpa only [sourceCut,mul_neg,sub_eq_add_neg] using!
    regularized_cut_transverse dd.hasDerivAt dp.hasDerivAt dn xp.ne' hit
      (slope h ⟨hh.1,h₁⟩ δ δ.2 (k δ) ki).ne'

end Trefoil.MovingFocus
