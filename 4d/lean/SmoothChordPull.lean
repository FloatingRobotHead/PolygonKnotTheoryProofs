import KnotRemanence.GPVChordPullGeometry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
namespace KnotRemanence.SmoothPull
open Set Topology
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 800000

private def cut : ContDiffBump (0 : ℝ) := ⟨3/4,1,by norm_num,by norm_num⟩

def weight (y : ℝ) := cut y / (1 + 4*y^2)

private theorem den (y : ℝ) : 0 < 1+4*y^2 := by positivity

theorem weight_smooth : ContDiff ℝ ∞ weight :=
  cut.contDiff.div (by fun_prop) (fun y => (den y).ne')

private theorem wt_bounds (y : ℝ) : weight y ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg cut.nonneg (den y).le,(div_le_iff₀ (den y)).mpr ?_⟩
  have h : cut y ≤ 1 := cut.le_one
  nlinarith [sq_nonneg y]

private theorem cut_one {y : ℝ} (h : |y| ≤ 3/4) : cut y = 1 :=
  cut.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,cut] using h)

theorem weight_outside {y : ℝ} (h : 1 ≤ |y|) : weight y = 0 := by
  have e := cut.zero_of_le_dist (x := y) (by simpa [cut,Real.dist_eq] using h)
  simp [weight,e]

def strand (z t y : ℝ) := pullPoint (-(1/16) + t / 8 * weight y) y z

theorem strand_smooth (z t : ℝ) : ContDiff ℝ ∞ (strand z t) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul weight_smooth)
  · exact contDiff_id
  · exact contDiff_const

theorem crossing_roots (y : ℝ) : weight y = 1/2 ↔ y = -(1/2) ∨ y = 1/2 := by
  constructor
  · intro h
    have eq := (div_eq_iff (den y).ne').mp h
    have upper : cut y ≤ 1 := cut.le_one
    have sq : y^2 ≤ 1/4 := by nlinarith
    have hb : |y| ≤ 3/4 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    rw [cut_one hb] at eq
    have fact : (y+1/2)*(y-1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp fact with a|a
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl|rfl) <;> norm_num [weight,cut_one (by norm_num : |(-(1/2):ℝ)|≤3/4),
      cut_one (by norm_num : |(1/2:ℝ)|≤3/4)]

private theorem deriv_inner {y : ℝ} (h : |y| < 3/4) :
    HasDerivAt (fun b => strand 0 1 b 0) (-(8*y)/(8*(1+4*y^2)^2)) y := by
  have one := cut.eventuallyEq_one_of_mem_ball (x := y) (by simpa [Metric.mem_ball,Real.dist_eq,cut] using h)
  have cd : HasDerivAt (fun x : ℝ => 1+4*x^2) (8*y) y := by
    convert (hasDerivAt_const y (1:ℝ)).add (((hasDerivAt_id y).pow 2).const_mul 4) using 1
    · rfl
    · simp; ring
  have dh := (hasDerivAt_const y (-(1/16):ℝ)).add
    ((((hasDerivAt_const y (1:ℝ)).div cd (den y).ne')).const_mul (1/8:ℝ))
  apply HasDerivAt.congr_of_eventuallyEq _ (by
    filter_upwards [one] with b hb
    change -(1/16)+(1:ℝ)/8*(cut b/(1+4*b^2)) = _
    rw [show cut b = 1 from hb]
    )
  convert dh using 1
  field_simp
  ring

theorem crossing_slopes :
    HasDerivAt (fun b => strand 0 1 b 0) (1/8) (-(1/2)) ∧
    HasDerivAt (fun b => strand 0 1 b 0) (-(1/8)) (1/2) := by
  constructor
  · convert deriv_inner (by norm_num : |(-(1/2):ℝ)|<3/4) using 1; norm_num
  · convert deriv_inner (by norm_num : |(1/2:ℝ)|<3/4) using 1; norm_num

/-- Horizontal motion of one fiber, with compact support in x. -/
private def slide : AmbientIsotopy ℝ :=
  smallDisplacementAmbientIsotopy (k := ⟨1/8,by norm_num⟩) (by change (1/8:ℝ)<1; norm_num)
    (fun t x => (t:ℝ)/8 * pullWindow 2 x)
    ((continuous_fst.subtype_val.div_const _).mul ((pullWindow_lipschitz 2).continuous.comp continuous_snd))
    (fun t => by
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro x y
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg t.property.1 (by norm_num) : 0 ≤ (t:ℝ)/8)]
      have h := lipschitzWith_iff_norm_sub_le.mp (pullWindow_lipschitz 2) x y
      simp only [NNReal.coe_one,one_mul] at h
      exact (mul_le_mul_of_nonneg_left h (div_nonneg t.property.1 (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (by change (t:ℝ)/8 ≤ 1/8; linarith [t.property.2]) (norm_nonneg _)))
    (by simp)

private theorem slide_apply (t : unitInterval) (x : ℝ) :
    slide.homeomorph t x = x + (t:ℝ)/8 * pullWindow 2 x := rfl

attribute [local irreducible] slide

private def clock (z : ℝ) (t : unitInterval) (y b : ℝ) : unitInterval :=
  ⟨(t:ℝ)*weight y*pullWindow 1 (b-z),
    mul_nonneg (mul_nonneg t.property.1 (wt_bounds y).1) (pullWindow_nonneg _ _),
    ((mul_le_of_le_one_right (mul_nonneg t.property.1 (wt_bounds y).1) (pullWindow_le_one _ _)).trans
      ((mul_le_of_le_one_right t.property.1 (wt_bounds y).2).trans t.property.2))⟩

private theorem clock_cont (z : ℝ) : Continuous (fun p : unitInterval × PullSpace =>
    clock z p.1 (p.2 1) (p.2 2)) := by
  apply Continuous.subtype_mk
  exact ((continuous_fst.subtype_val.mul (weight_smooth.continuous.comp
    ((continuous_apply 1).comp continuous_snd))).mul ((pullWindow_lipschitz 1).continuous.comp
      (((continuous_apply 2).comp continuous_snd).sub continuous_const)))

attribute [local irreducible] clock

private def along (z : ℝ) (inv : Bool) (t : unitInterval) (p : PullSpace) : PullSpace :=
  let H := slide.homeomorph (clock z t (p 1) (p 2))
  pullPoint (if inv then H.symm (p 0) else H (p 0)) (p 1) (p 2)

private theorem along_cont (z : ℝ) (inv : Bool) :
    Continuous (fun p : unitInterval × PullSpace => along z inv p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · cases inv
    · change Continuous (fun p : unitInterval × PullSpace => slide.homeomorph (clock z p.1 (p.2 1) (p.2 2)) (p.2 0))
      exact slide.continuous.comp ((clock_cont z).prodMk ((continuous_apply (0:Fin 3)).comp (continuous_snd : Continuous (Prod.snd : unitInterval × PullSpace → PullSpace))))
    · change Continuous (fun p : unitInterval × PullSpace => (slide.homeomorph (clock z p.1 (p.2 1) (p.2 2))).symm (p.2 0))
      exact slide.continuous_symm.comp ((clock_cont z).prodMk ((continuous_apply (0:Fin 3)).comp (continuous_snd : Continuous (Prod.snd : unitInterval × PullSpace → PullSpace))))
  · change Continuous (fun p : unitInterval × PullSpace => p.2 1)
    exact (continuous_apply (1:Fin 3)).comp (continuous_snd : Continuous (Prod.snd : unitInterval × PullSpace → PullSpace))
  · change Continuous (fun p : unitInterval × PullSpace => p.2 2)
    exact (continuous_apply (2:Fin 3)).comp (continuous_snd : Continuous (Prod.snd : unitInterval × PullSpace → PullSpace))

def motion (z : ℝ) : AmbientIsotopy PullSpace where
  homeomorph t :=
    { toFun := along z false t
      invFun := along z true t
      left_inv := fun p => by ext i; fin_cases i <;> simp [along]
      right_inv := fun p => by ext i; fin_cases i <;> simp [along]
      continuous_toFun := (along_cont z false).comp ((continuous_const (y := t)).prodMk (continuous_id : Continuous (id : PullSpace → PullSpace)))
      continuous_invFun := (along_cont z true).comp ((continuous_const (y := t)).prodMk (continuous_id : Continuous (id : PullSpace → PullSpace))) }
  continuous := along_cont z false
  continuous_symm := along_cont z true
  start := by
    ext p i
    fin_cases i
    · change slide.homeomorph (clock z 0 (p 1) (p 2)) (p 0) = p 0
      simp [slide_apply,clock]
    · rfl
    · rfl

theorem motion_apply (z : ℝ) (t : unitInterval) (p : PullSpace) :
    (motion z).homeomorph t p =
      pullPoint (p 0 + ((t:ℝ)*weight (p 1)*pullWindow 1 (p 2-z))/8*pullWindow 2 (p 0)) (p 1) (p 2) := by
  change pullPoint (slide.homeomorph _ _) _ _ = _
  rw [slide_apply]
  simp only [clock]

theorem moves_strand (z : ℝ) (t : unitInterval) (y : ℝ) :
    (motion z).homeomorph t (strand z 0 y) = strand z t y := by
  rw [motion_apply]
  ext i
  fin_cases i
  · change (-(1/16)+(0:ℝ)/8*weight y) + _ = -(1/16)+(t:ℝ)/8*weight y
    norm_num [strand,pullWindow]
    ring
  · rfl
  · rfl

theorem fixes_outside (z : ℝ) (t : unitInterval) (p : PullSpace)
    (h : 2 ≤ |p 0| ∨ 1 ≤ |p 1| ∨ 1 ≤ |p 2-z|) : (motion z).homeomorph t p = p := by
  rw [motion_apply]
  ext i
  fin_cases i
  · change p 0 + _ = p 0
    rcases h with h|h|h
    · simp [pullWindow_eq_zero _ _ h]
    · simp [weight_outside h]
    · simp [pullWindow_eq_zero _ _ h]
  · rfl
  · rfl

end
end KnotRemanence.SmoothPull
