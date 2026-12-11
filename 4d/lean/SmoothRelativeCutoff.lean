import SmoothSmallDisplacement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
namespace KnotRemanence.MarkedPlane
open Set Filter Metric Topology
open scoped NNReal ContDiff
noncomputable section

/-- A fixed smooth compactly supported cutoff is rescaled to radius r.
Only the part of the field inside the ball of local Lipschitz control is used. -/
private theorem cutoff_bound (β : ProjectionPlane → ℝ) {L : ℝ≥0} (lip : LipschitzWith L β)
    (unit : ∀ x, ‖β x‖ ≤ 1) {r : ℝ} (hr : 0<r)
    (zero : ∀ x : ProjectionPlane, r ≤ ‖x‖ → β (r⁻¹ • x)=0)
    (v : ProjectionPlane → ProjectionPlane) (v0 : v 0=0) {k : ℝ≥0}
    (localLip : LipschitzOnWith k v (ball 0 r)) :
    LipschitzWith ((1+L)*k) (fun x : ProjectionPlane => β (r⁻¹ • x) • v x) := by
  let b (x : ProjectionPlane) := β (r⁻¹ • x)
  have diff (x y : ProjectionPlane) : ‖b x-b y‖ ≤ L/r*‖x-y‖ := by
    refine (lipschitzWith_iff_norm_sub_le.mp lip _ _).trans_eq ?_
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    ring
  have Lpos : 0 ≤ (L:ℝ)/r := div_nonneg L.coe_nonneg hr.le
  have normv (x : ProjectionPlane) (hx : x∈ball (0:ProjectionPlane) r) : ‖v x‖ ≤ (k:ℝ)*r := by
    have a := lipschitzOnWith_iff_norm_sub_le.mp localLip hx (mem_ball_self hr)
    rw [v0,sub_zero,sub_zero] at a
    exact a.trans (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ r from le_of_lt (by simpa [mem_ball] using hx)) k.coe_nonneg)
  have bound (x y : ProjectionPlane) (hx : x∈ball (0:ProjectionPlane) r) :
      ‖b x • v x-b y • v y‖ ≤ ((1:ℝ)+L)*k*‖x-y‖ := by
    have term : ‖(b x-b y) • v x‖ ≤ (L/r*‖x-y‖)*((k:ℝ)*r) := by
      rw [norm_smul]
      exact mul_le_mul (diff x y) (normv x hx) (norm_nonneg _) (mul_nonneg Lpos (norm_nonneg _))
    have part : ‖b y • (v x-v y)‖ ≤ (k:ℝ)*‖x-y‖ := by
      by_cases hy : y ∈ ball (0:ProjectionPlane) r
      · rw [norm_smul]
        simpa only [one_mul] using mul_le_mul (unit _) (lipschitzOnWith_iff_norm_sub_le.mp localLip hx hy)
          (norm_nonneg _) zero_le_one
      · have zy : b y=0 := zero _ (le_of_not_gt (by simpa [mem_ball] using hy))
        rw [zy,zero_smul,norm_zero]
        exact mul_nonneg k.coe_nonneg (norm_nonneg _)
    have split : b x • v x-b y • v y = (b x-b y) • v x+b y • (v x-v y) := by rw [sub_smul,smul_sub]; abel
    rw [split]
    refine (norm_add_le _ _).trans ((add_le_add term part).trans_eq ?_)
    field_simp; ring
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  change ‖b x • v x-b y • v y‖ ≤ ((1:ℝ)+L)*k*‖x-y‖
  by_cases hx : x∈ball (0:ProjectionPlane) r
  · exact bound _ _ hx
  by_cases hy : y∈ball (0:ProjectionPlane) r
  · simpa only [norm_sub_rev] using bound y x hy
  have zx : b x=0 := zero _ (le_of_not_gt (by simpa [mem_ball] using hx))
  have zy : b y=0 := zero _ (le_of_not_gt (by simpa [mem_ball] using hy))
  simp [zx,zy,mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤1+L) k.coe_nonneg) (norm_nonneg (x-y))]

/-- One positive constant works for all centers (written in centered coordinates),
all neighborhoods and all locally fixed subsets of a germ. The constructed
global displacement and inverse motion have genuine smooth endpoints. -/
theorem exists_smooth_cutoff_threshold :
    ∃ ε : ℝ≥0, 0<ε ∧ ∀ (F : ProjectionPlane → ProjectionPlane) (T : ProjectionPlane →L[ℝ] ProjectionPlane)
      (u A : Set ProjectionPlane), F 0=0 → HasStrictFDerivAt F T 0 →
      ‖T - ContinuousLinearMap.id ℝ ProjectionPlane‖₊ < ε →
      (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x) → u ∈ 𝓝 0 →
      (∀ᶠ x in 𝓝 0, x∈A → F x=x) →
      ∃ (d : ProjectionPlane → ProjectionPlane) (k : ℝ≥0), ContDiff ℝ ∞ d ∧ k<1 ∧ LipschitzWith k d ∧
        (∀ᶠ x in 𝓝 0, d x=F x-x) ∧ ∀ x, x∉u ∨ x∈A → d x=0 := by
  let β : ContDiffBump (0:ProjectionPlane) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport β.hasCompactSupport
    (β.contDiff : ContDiff ℝ ∞ (β : ProjectionPlane → ℝ)) (by simp)
  let ε := ((1:ℝ≥0)+L)⁻¹
  have positive : 0 < (1:ℝ≥0)+L := by positivity
  refine ⟨ε,inv_pos.mpr positive,?_⟩
  intro F T u A fix der small smooth openU fixed
  obtain ⟨k,above,below⟩ := exists_between small
  have hd := der.sub (hasStrictFDerivAt_id (𝕜:=ℝ) (0:ProjectionPlane))
  obtain ⟨s,hs,ks⟩ := hd.exists_lipschitzOnWith_of_nnNorm_lt k above
  let v (x : ProjectionPlane) := F x-x
  have v0 : v 0=0 := by simp [v,fix]
  obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (inter_mem openU (smooth.and fixed)))
  let d (x : ProjectionPlane) := β (r⁻¹ • x) • v x
  have βsmooth : ContDiff ℝ ∞ (fun x : ProjectionPlane => β (r⁻¹ • x)) :=
    β.contDiff.comp (show ContDiff ℝ ∞ (fun x : ProjectionPlane => r⁻¹ • x) by fun_prop)
  have βzero (x : ProjectionPlane) (hx : r/2 ≤ ‖x‖) : β (r⁻¹ • x)=0 := by
    apply β.zero_of_le_dist
    change 1/2 ≤ dist (r⁻¹ • x) 0
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,←div_eq_inv_mul]
    exact (le_div_iff₀ hr).mpr (by linarith)
  have dSmooth : ContDiff ℝ ∞ d := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈ball (0:ProjectionPlane) r
    · exact βsmooth.contDiffAt.smul ((incl hx).2.2.1.sub contDiffAt_id)
    · have bound : r ≤ ‖x‖ := by simpa [mem_ball] using hx
      have near : ∀ᶠ y in 𝓝 x, r/2 < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds (show r/2 < ‖x‖ from (half_lt_self hr).trans_le bound)
      apply (contDiffAt_const (c:=(0:ProjectionPlane))).congr_of_eventuallyEq
      filter_upwards [near] with y hy
      simp [d,βzero y hy.le]
  have betaOne : ∀ᶠ x : ProjectionPlane in 𝓝 0, β (r⁻¹ • x)=1 := by
    have near := ball_mem_nhds (0:ProjectionPlane) (by positivity : 0<r/4)
    filter_upwards [near] with x hx
    apply β.one_of_mem_closedBall
    change dist (r⁻¹ • x) 0 ≤ 1/4
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,←div_eq_inv_mul]
    apply (div_le_iff₀ hr).mpr
    have h : ‖x‖ < r/4 := by simpa [mem_ball] using hx
    linarith
  have smallK : ((1:ℝ≥0)+L)*k<1 := by
    have eq : ((1:ℝ≥0)+L)*ε=1 := mul_inv_cancel₀ positive.ne'
    exact (mul_lt_mul_of_pos_left below positive).trans_eq eq
  refine ⟨d,((1:ℝ≥0)+L)*k,dSmooth,smallK,cutoff_bound β lip (fun x => ?_)
    hr (fun x hx => βzero _ (by linarith)) v v0 (ks.mono (fun _ hx => (incl hx).1)),?_,?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg β.nonneg]; exact β.le_one
  · filter_upwards [betaOne] with x hx
    simp only [d,hx,one_smul,v]
  · intro x hx
    by_cases hb : x∈ball (0:ProjectionPlane) r
    · rcases hx with h|h
      · exact (h (incl hb).2.1).elim
      · simp only [d,v,(incl hb).2.2.2 h,sub_self,smul_zero]
    · have h : r≤‖x‖ := by simpa [mem_ball] using hb
      simp [d,βzero _ (by linarith : r/2 ≤ ‖x‖)]

#print axioms exists_smooth_cutoff_threshold
end
end KnotRemanence.MarkedPlane
