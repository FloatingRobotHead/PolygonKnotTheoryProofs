import TrexagonCompat
import FocusCutContinuation

noncomputable section
namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology
open private cutLinear_hasDerivAt cutLinear_bounds from FocusCutContinuation

theorem cut_pencil_height_hasDerivAt {xa xb ya yb k : ℝ} (ψ : ℝ → ℝ)
    (xn : cutLinear xa xb k≠0)
    (diff : DifferentiableAt ℝ ψ (cutLinear ya yb k/cutLinear xa xb k)) :
    HasDerivAt (cutPencilHeight xa xb ya yb ψ)
      ((xb-xa)*ψ (cutLinear ya yb k/cutLinear xa xb k)+
        cutLinear xa xb k*(deriv ψ (cutLinear ya yb k/cutLinear xa xb k)*
          (((yb-ya)*cutLinear xa xb k-cutLinear ya yb k*(xb-xa))/(cutLinear xa xb k)^2))) k :=
  (cutLinear_hasDerivAt xa xb k).mul
    (diff.hasDerivAt.comp k ((cutLinear_hasDerivAt ya yb k).div
      (cutLinear_hasDerivAt xa xb k) xn))

theorem regularized_cut_residual_deriv_positive {xa xb ya yb za zb h L δ k : ℝ}
    (hp : 0<h) (hd : 0≤δ) (Ln : 0≤L) (ψ : ℝ → ℝ)
    (lip : ∀ u∈Icc (0:ℝ) 1, ∀ v∈Icc (0:ℝ) 1,
      |cutPencilHeight xa xb ya yb ψ v-cutPencilHeight xa xb ya yb ψ u|≤L*|v-u|)
    (gap : L<zb-za) (hk : k∈Ioo (0:ℝ) 1)
    (xn : cutLinear xa xb k≠0)
    (diff : DifferentiableAt ℝ ψ (cutLinear ya yb k/cutLinear xa xb k)) :
    0<deriv (regularizedCutResidual xa xb ya yb za zb h ψ δ) k := by
  have bound : |deriv (cutPencilHeight xa xb ya yb ψ) k|≤L := by
    apply (show ‖deriv (cutPencilHeight xa xb ya yb ψ) k‖≤L from ?_)
    apply norm_deriv_le_of_lip' Ln
    filter_upwards [Icc_mem_nhds hk.1 hk.2] with v hv
    simpa only [Real.norm_eq_abs] using! lip k ⟨hk.1.le,hk.2.le⟩ v hv
  have derivative := (cutLinear_hasDerivAt (za-δ*h) (zb+δ*h) k).sub
    (cut_pencil_height_hasDerivAt ψ xn diff).differentiableAt.hasDerivAt
  change HasDerivAt (regularizedCutResidual xa xb ya yb za zb h ψ δ)
    ((zb+δ*h)-(za-δ*h)-deriv (cutPencilHeight xa xb ya yb ψ) k) k at derivative
  rw [derivative.deriv]
  have upper := (le_abs_self (deriv (cutPencilHeight xa xb ya yb ψ) k)).trans bound
  nlinarith [mul_nonneg hd hp.le]

theorem symmetric_focal_residual_deriv_positive (x y z ψ : ℝ → ℝ) {m M C b : ℝ}
    (hm : 0<m) (hM : 0<M) (hC : 0≤C) (hb : 0<b)
    (source : ∀ᶠ s in 𝓝 (0:ℝ), x s∈Icc m M ∧ |y s|≤C*s^2)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b))
    (aψ : AnalyticAt ℝ ψ 0) (order : aψ.order=2) :
    ∃ r>0, ∀ h∈Ioo (0:ℝ) r, ∀ δ≥(0:ℝ), ∀ k∈Ioo (0:ℝ) 1,
      0<deriv (regularizedCutResidual (x (-h)) (x h) (y (-h)) (y h)
        (z (-h)) (z h) h ψ δ) k := by
  obtain ⟨η,ηp,D,Dp,E,Ep,diff,height,slope⟩ := quadratic_pencil_differential_bounds aψ order
  let Q := (2*M*D/m^2+4*M^2*E/m^3)*C^2
  have Qn : 0≤Q := by dsimp [Q]; positivity
  have signs := regularized_height_sign z hb (C := 1) zero_le_one
    (D := Q+1) (by positivity) jet
  have small : ∀ᶠ s in 𝓝 (0:ℝ), C*s^2/m<η :=
    (show ContinuousAt (fun s : ℝ => C*s^2/m) 0 by fun_prop).tendsto.eventually_lt_const
      (by simpa using! ηp)
  obtain ⟨r,rp,window⟩ := Metric.mem_nhds_iff.mp
    ((source.and small).and (eventually_nhdsWithin_iff.mp signs))
  refine ⟨r,rp,?_⟩
  intro h hh δ hd k hk
  have near : |h|<r := by simpa only [abs_of_pos hh.1] using! hh.2
  have pos := window (show h∈Metric.ball (0:ℝ) r by simpa [Metric.mem_ball,Real.dist_eq] using! near)
  have neg := window (show -h∈Metric.ball (0:ℝ) r by simpa [Metric.mem_ball,Real.dist_eq] using! near)
  let H := (Q+1)*h^4
  have Hn : 0≤H := by dsimp [H]; positivity
  have upper : H<z h := by
    have sg := pos.2 hh.1.ne' (h^2) H 0
      (by simp [abs_of_nonneg (sq_nonneg h)])
      (by simp [H,abs_of_nonneg Hn,←pow_mul]) (by norm_num)
    have sg' := pos_of_mul_pos_right sg hh.1.le
    simpa only [zero_mul,add_zero,sub_pos] using! sg'
  have lower : z (-h)< -H := by
    have sg := neg.2 (neg_ne_zero.mpr hh.1.ne') ((-h)^2) (-H) 0
      (by simp [abs_of_nonneg (sq_nonneg (-h))])
      (by simp [H,abs_of_nonneg Hn,←pow_mul]) (by norm_num)
    have sg' := neg_of_mul_pos_right sg (neg_nonpos.mpr hh.1.le)
    simpa only [zero_mul,add_zero,sub_neg] using! sg'
  let L := (2*M*D/m^2+4*M^2*E/m^3)*(C*h^2)^2
  have Ln : 0≤L := by dsimp [L]; positivity
  have gap : L<z h-z (-h) := by
    have equal : L=Q*h^4 := by dsimp [L,Q]; ring
    have less : Q*h^4≤H := by dsimp [H]; nlinarith [pow_nonneg hh.1.le 4]
    rw [equal]
    linarith
  have yneg : |y (-h)|≤C*h^2 := by simpa using! neg.1.1.2
  have bounds := cutLinear_bounds neg.1.1.1 pos.1.1.1 ⟨hk.1.le,hk.2.le⟩
  have xp : 0<cutLinear (x (-h)) (x h) k := hm.trans_le bounds.1
  have ybound : |cutLinear (y (-h)) (y h) k|≤C*h^2 :=
    abs_le.mpr (cutLinear_bounds (abs_le.mp yneg) (abs_le.mp pos.1.1.2) ⟨hk.1.le,hk.2.le⟩)
  have pencilBound : |cutLinear (y (-h)) (y h) k/cutLinear (x (-h)) (x h) k|≤η := by
    rw [abs_div,abs_of_pos xp]
    exact (div_le_div₀ (by positivity) ybound hm bounds.1).trans pos.1.2.le
  exact regularized_cut_residual_deriv_positive hh.1 hd Ln ψ
    (cut_pencil_height_lipschitz hm hM (by positivity) Dp.le Ep.le neg.1.1.1 pos.1.1.1
      yneg pos.1.1.2 pos.1.2.le ψ diff height slope)
    gap hk xp.ne' (diff _ (abs_le.mp pencilBound))

end Trefoil.MovingFocus
