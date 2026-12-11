import TrexagonCompat
import FocusCutContinuation
import Trefoil.RadialJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

theorem analytic_radial_local_inverse {f : ℝ → ℝ}
    (af : AnalyticAt ℝ f 0) (fzero : f 0=0) (df : deriv f 0≠0) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0=0 ∧ deriv u 0=(deriv f 0)⁻¹ ∧
      (∀ᶠ θ in 𝓝 (0:ℝ), f (u θ)=θ) ∧ (∀ᶠ s in 𝓝 (0:ℝ), u (f s)=s) := by
  have hd := (af.contDiffAt (n := 1)).hasStrictDerivAt_deriv (by norm_num)
  have strict := hd.hasStrictFDerivAt_equiv df
  let H := strict.toOpenPartialHomeomorph f
  have zero : H 0=0 := fzero
  have analytic : AnalyticAt ℝ H.symm 0 := by
    rw [←zero]
    exact H.analyticAt_symm' strict.mem_toOpenPartialHomeomorph_source af strict.hasFDerivAt.fderiv
  have value : H.symm 0=0 := by
    simpa only [zero] using! H.left_inv strict.mem_toOpenPartialHomeomorph_source
  have derivative : deriv H.symm 0=(deriv f 0)⁻¹ := by
    simpa only [fzero] using! (hd.to_localInverse df).hasDerivAt.deriv
  refine ⟨H.symm,analytic,value,derivative,?_,?_⟩
  · simpa only [fzero] using! strict.eventually_right_inverse
  · exact strict.eventually_left_inverse

theorem analytic_order_comp_local_parameter {f u : ℝ → ℝ} {n : ℕ}
    (af : AnalyticAt ℝ f 0) (au : AnalyticAt ℝ u 0)
    (u0 : u 0=0) (du : deriv u 0≠0) (order : af.order=n) :
    (af.comp_of_eq au u0).order=n := by
  have uorder : au.order=1 := by
    apply order_of_first_derivative_term au (n := 1)
    · intro j hj
      have : j=0 := by omega
      simpa only [this,iteratedDeriv_zero] using! u0
    · simpa only [iteratedDeriv_one] using! du
  obtain ⟨g,ag,gn,gfactor⟩ := af.order_eq_nat_iff.mp order
  obtain ⟨v,av,vn,vfactor⟩ := au.order_eq_nat_iff.mp uorder
  apply (af.comp_of_eq au u0).order_eq_nat_iff.mpr
  refine ⟨fun θ => (v θ)^n*g (u θ),(av.pow n).mul (ag.comp_of_eq au u0),?_,?_⟩
  · exact mul_ne_zero (pow_ne_zero _ vn) (by simpa only [u0] using! gn)
  · have tendstoU : Tendsto u (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by simpa only [u0] using! au.continuousAt.tendsto
    have through := tendstoU.eventually gfactor
    filter_upwards [vfactor,through] with θ hv hg
    simp only [Function.comp_def,sub_zero,smul_eq_mul,pow_one] at hv hg ⊢
    rw [hg,hv,mul_pow]
    ring

theorem analytic_source_endpoint_pencil (X Y Z : ℝ → ℝ)
    (aX : AnalyticAt ℝ X 0) (aY : AnalyticAt ℝ Y 0) (aZ : AnalyticAt ℝ Z 0)
    (Xn : X 0≠0) (Y0 : Y 0=0) (dY : deriv Y 0≠0) (Zorder : aZ.order=2) :
    ∃ u d ψ : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ d 0 ∧
      (∃ aψ : AnalyticAt ℝ ψ 0, aψ.order=2) ∧ u 0=0 ∧ d 0=X 0 ∧
      (∀ᶠ θ in 𝓝 (0:ℝ), outerPoint d ψ θ=(X (u θ),Y (u θ),Z (u θ))) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), u (Y s/X s)=s) := by
  let f (s : ℝ) := Y s/X s
  have af : AnalyticAt ℝ f 0 := aY.div aX Xn
  have f0 : f 0=0 := by simp [f,Y0]
  have fderiv : deriv f 0=deriv Y 0/X 0 := by
    change deriv (Y / X) 0 = _
    rw [(aY.differentiableAt.hasDerivAt.div aX.differentiableAt.hasDerivAt Xn).deriv]
    simp only [Y0,zero_mul,sub_zero]
    field_simp <;> ring
  have df : deriv f 0≠0 := by rw [fderiv]; exact div_ne_zero dY Xn
  obtain ⟨u,au,u0,du,right,left⟩ := analytic_radial_local_inverse af f0 df
  let d (θ : ℝ) := X (u θ)
  let ψ (θ : ℝ) := Z (u θ)/d θ
  have ad : AnalyticAt ℝ d 0 := aX.comp_of_eq au u0
  have d0 : d 0=X 0 := by simp [d,u0]
  have azu : AnalyticAt ℝ (fun θ => Z (u θ)) 0 := aZ.comp_of_eq au u0
  have aψ : AnalyticAt ℝ ψ 0 := azu.div ad (by simpa only [d0] using! Xn)
  have zuorder : azu.order=2 := analytic_order_comp_local_parameter aZ au u0
    (by rw [du]; exact inv_ne_zero df) Zorder
  have ψorder : aψ.order=2 := by
    obtain ⟨g,ag,gn,factor⟩ := azu.order_eq_nat_iff.mp zuorder
    apply aψ.order_eq_nat_iff.mpr
    refine ⟨fun θ => g θ/d θ,ag.div ad (by simpa only [d0] using! Xn),?_,?_⟩
    · exact div_ne_zero gn (by simpa only [d0] using! Xn)
    · filter_upwards [factor] with θ hθ
      simp only [sub_zero,smul_eq_mul] at hθ ⊢
      dsimp [ψ]
      rw [hθ]
      ring
  have nonzero : ∀ᶠ θ in 𝓝 (0:ℝ), d θ≠0 :=
    ad.continuousAt.eventually_ne (by simpa only [d0] using! Xn)
  refine ⟨u,d,ψ,au,ad,⟨aψ,ψorder⟩,u0,d0,?_,left⟩
  filter_upwards [right,nonzero] with θ inverse dn
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change d θ*θ=Y (u θ)
    calc d θ*θ = d θ*(Y (u θ)/d θ) := congrArg (fun v => d θ*v) inverse.symm
         _ = Y (u θ) := mul_div_cancel₀ _ dn
  · change d θ*(Z (u θ)/d θ)=Z (u θ)
    exact mul_div_cancel₀ _ dn

theorem symmetric_cut_on_source_branch (x y z X Y Z : ℝ → ℝ) {m M C b ε : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hC : 0 ≤ C) (hb : 0 < b) (ep : 0 < ε)
    (source : ∀ᶠ s in 𝓝 (0:ℝ), x s ∈ Icc m M ∧ |y s| ≤ C*s^2)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b))
    (aX : AnalyticAt ℝ X 0) (aY : AnalyticAt ℝ Y 0) (aZ : AnalyticAt ℝ Z 0)
    (far : M < X 0) (Y0 : Y 0=0) (dY : deriv Y 0≠0) (Zorder : aZ.order=2) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ τ w : C(RegularizationStrength,ℝ),
      (Continuous (fun δ => (X (τ δ),Y (τ δ),Z (τ δ)))) ∧
      ∀ δ : RegularizationStrength,
        |τ δ| < ε ∧ (k δ : ℝ) ∈ Ioo (0:ℝ) 1 ∧ w δ ∈ Ioo (0:ℝ) 1 ∧
        cutMix (sourceCut x y z (-h) δ) (sourceCut x y z h δ) (k δ) =
          w δ • (X (τ δ),Y (τ δ),Z (τ δ)) ∧ |Z (τ δ)| ≤ B*h^4 := by
  obtain ⟨u,d,ψ,au,ad,⟨aψ,order⟩,u0,d0,pencil,_⟩ :=
    analytic_source_endpoint_pencil X Y Z aX aY aZ (hM.trans far).ne' Y0 dY Zorder
  obtain ⟨r₀,r₀p,selection⟩ := symmetric_focal_cut_continuous x y z d ψ
    hm hM hC hb source jet ad (by rwa [d0]) aψ order
  have smallU : ∀ᶠ θ in 𝓝 (0:ℝ), |u θ| < ε :=
    au.continuousAt.tendsto.abs.eventually_lt_const (by simpa only [u0,abs_zero] using! ep)
  obtain ⟨D,Dp,ψbound⟩ := quadratic_outer_height_bound aψ order
  let M₁ := |d 0|+1
  have M₁p : 0 < M₁ := by dsimp [M₁]; positivity
  have dbound : ∀ᶠ θ in 𝓝 (0:ℝ), |d θ| < M₁ :=
    ad.continuousAt.tendsto.abs.eventually_lt_const (by dsimp [M₁]; linarith)
  let B := M₁*D*(C/m)^2+1
  have Bp : 0 < B := by dsimp [B]; positivity
  obtain ⟨ρ,ρp,hρ⟩ := Metric.mem_nhds_iff.mp
    (pencil.and (smallU.and (au.eventually_continuousAt.and (dbound.and ψbound))))
  have smallH : ∀ᶠ h in 𝓝 (0:ℝ), C*h^2/m < ρ :=
    (show ContinuousAt (fun h : ℝ => C*h^2/m) 0 by fun_prop).tendsto.eventually_lt_const
      (by simpa using! ρp)
  obtain ⟨r₁,r₁p,hr₁⟩ := Metric.mem_nhds_iff.mp smallH
  refine ⟨B,Bp,min r₀ r₁,lt_min r₀p r₁p,?_⟩
  intro h hh
  obtain ⟨k,θ,w,cp,all⟩ := selection h ⟨hh.1,hh.2.trans_le (min_le_left _ _)⟩
  have hsmall : C*h^2/m < ρ := hr₁ (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh.1]
    exact hh.2.trans_le (min_le_right _ _))
  have inρ (δ : RegularizationStrength) : θ δ ∈ Metric.ball (0:ℝ) ρ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (all δ).1.trans_lt hsmall
  have cu : Continuous (fun δ => u (θ δ)) := continuous_iff_continuousAt.mpr
    (fun δ => (hρ (inρ δ)).2.2.1.comp θ.continuous.continuousAt)
  let τ : C(RegularizationStrength,ℝ) := ⟨fun δ => u (θ δ),cu⟩
  refine ⟨k,τ,w,?_,?_⟩
  · exact cp.congr (fun δ => (hρ (inρ δ)).1)
  · intro δ
    obtain ⟨_,ki,wi,ct,_⟩ := all δ
    refine ⟨(hρ (inρ δ)).2.1,ki,wi,?_,?_⟩
    · simpa only [(hρ (inρ δ)).1] using! ct
    · have eq : d (θ δ)*ψ (θ δ)=Z (τ δ) :=
        congrArg (fun p : CutPoint => p.2.2) (hρ (inρ δ)).1
      have sq : (θ δ)^2 ≤ (C*h^2/m)^2 := by
        simpa using! pow_le_pow_left₀ (abs_nonneg _) (all δ).1 2
      rw [←eq,abs_mul]
      calc |d (θ δ)| *|ψ (θ δ)| ≤ M₁*(D*(θ δ)^2) :=
            mul_le_mul (hρ (inρ δ)).2.2.2.1.le (hρ (inρ δ)).2.2.2.2 (abs_nonneg _) M₁p.le
           _ ≤ M₁*(D*(C*h^2/m)^2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq Dp.le) M₁p.le
           _ = (M₁*D*(C/m)^2)*h^4 := by ring
           _ ≤ B*h^4 := mul_le_mul_of_nonneg_right
             (by dsimp [B]; linarith) (pow_nonneg hh.1.le 4)

end Trefoil.MovingFocus
