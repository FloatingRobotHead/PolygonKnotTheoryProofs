import KnotRemanence.LongCutGauss
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section

private def line (t : ℝ) := 1/2 + t/32
private def w (t : ℝ) := Real.smoothTransition (t-4)
private def tail (t : ℝ) := 1-t⁻¹
private def right (t : ℝ) := line t + w t * (tail t-line t)

private theorem right_line {t : ℝ} (h : t ≤ 4) : right t = line t := by
  simp [right,w,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
private theorem right_tail {t : ℝ} (h : 5 ≤ t) : right t = tail t := by
  simp [right,w,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-4)]
private theorem line_d (t : ℝ) : HasDerivAt line (1/32) t := by
  exact (((hasDerivAt_id t).div_const 32).const_add (1/2 : ℝ))
private theorem tail_d {t : ℝ} (h : 0 < t) : HasDerivAt tail (t^2)⁻¹ t := by
  convert ((hasDerivAt_id t).inv h.ne').const_sub 1 using 1 <;> first | rfl | simp [div_eq_mul_inv]
private theorem right_smooth : ContDiff ℝ ∞ right := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases h : t < 4
  · apply (show ContDiff ℝ ∞ line by unfold line;fun_prop).contDiffAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu using right_line hu.le
  · have nt : t ≠ 0 := by linarith
    unfold right line w tail
    fun_prop (disch := assumption)

private theorem right_pos (t : ℝ) : 0 < deriv right t := by
  by_cases h : t < 4
  · have eq : right =ᶠ[𝓝 t] line := (gt_mem_nhds h).mono (fun u hu => right_line hu.le)
    rw [eq.deriv_eq,(line_d t).deriv]; norm_num
  by_cases he : 5 < t
  · have eq : right =ᶠ[𝓝 t] tail := (lt_mem_nhds he).mono (fun u hu => right_tail hu.le)
    rw [eq.deriv_eq,(tail_d (by linarith : 0 < t)).deriv]; positivity
  have ht : 0 < t := by linarith
  have wt : HasDerivAt w (deriv w t) t := ((show ContDiff ℝ ∞ w by unfold w; fun_prop).differentiable (by simp) t).hasDerivAt
  have d := (line_d t).add (wt.mul ((tail_d ht).sub (line_d t)))
  change HasDerivAt right _ t at d
  rw [d.deriv]
  simp only [Pi.sub_apply]
  have slope : 0 ≤ deriv w t := (show Monotone w from fun x y xy => Real.smoothTransition.monotone (by linarith)).deriv_nonneg
  have gap : 0 ≤ tail t-line t := by
    have iv : t⁻¹ ≤ (4:ℝ)⁻¹ := (inv_le_inv₀ ht (by norm_num)).mpr (le_of_not_gt h)
    dsimp [line,tail]; norm_num at iv; linarith
  have lo := Real.smoothTransition.nonneg (t-4)
  have hi := Real.smoothTransition.le_one (t-4)
  change 0 ≤ w t at lo
  change w t ≤ 1 at hi
  have pos : 0 < (t^2)⁻¹ := by positivity
  by_cases z : w t=0
  · rw [z]; nlinarith [mul_nonneg slope gap]
  · nlinarith [mul_nonneg slope gap,mul_pos (lt_of_le_of_ne lo (Ne.symm z)) pos]

/-- A smooth orientation-preserving clock with the exact reciprocal ends needed for
a standard long knot. Reflection gives the left half; both halves agree with
the same affine function in a full neighborhood of zero. -/
def smoothClock (t : ℝ) := if 0 ≤ t then right t else 1-right (-t)

private theorem clock_middle {t : ℝ} (h : |t| ≤ 4) : smoothClock t = line t := by
  obtain ⟨l,r⟩ := abs_le.mp h
  unfold smoothClock
  split
  · exact right_line r
  · rw [right_line (by linarith : -t ≤ 4)]; unfold line; ring

theorem smoothClock_smooth : ContDiff ℝ ∞ smoothClock := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases lt_trichotomy t 0 with h|rfl|h
  · apply ((contDiff_const.sub (right_smooth.comp contDiff_neg)) : ContDiff ℝ ∞ (fun z : ℝ => 1-right (-z))).contDiffAt.congr_of_eventuallyEq
    exact (gt_mem_nhds h).mono (fun _ hh => ite_eq_right (not_le.mpr hh))
  · apply (show ContDiff ℝ ∞ line by unfold line;fun_prop).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (-4:ℝ) < 0) (by norm_num : (0:ℝ)<4)] with t ht using clock_middle (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
  · exact right_smooth.contDiffAt.congr_of_eventuallyEq ((lt_mem_nhds h).mono (fun _ hh => ite_eq_left hh.le))

theorem smoothClock_speed (t : ℝ) : 0 < deriv smoothClock t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · have dt := (((right_smooth.differentiable (by simp) (-t)).hasDerivAt).comp t ((hasDerivAt_id t).neg)).const_sub 1
    have eq : smoothClock =ᶠ[𝓝 t] (fun z : ℝ => 1-right (-z)) := (gt_mem_nhds h).mono (fun _ hh => ite_eq_right (not_le.mpr hh))
    change HasDerivAt (fun z : ℝ => 1-right (-z)) _ t at dt
    rw [eq.deriv_eq,dt.deriv]; simpa using right_pos (-t)
  · have eq : smoothClock =ᶠ[𝓝 (0:ℝ)] line := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-4:ℝ)<0) (by norm_num : (0:ℝ)<4)] with t ht using clock_middle (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
    rw [eq.deriv_eq,(line_d 0).deriv]; norm_num
  · have eq : smoothClock =ᶠ[𝓝 t] right := (lt_mem_nhds h).mono (fun _ hh => ite_eq_left hh.le)
    rw [eq.deriv_eq]; exact right_pos t

theorem smoothClock_left {t : ℝ} (h : t ≤ -5) : smoothClock t = -t⁻¹ := by
  simp [smoothClock,show ¬0≤t by linarith,right_tail (show 5≤-t by linarith),tail]
theorem smoothClock_right {t : ℝ} (h : 5 ≤ t) : smoothClock t = 1-t⁻¹ := by
  simp [smoothClock,show 0≤t by linarith,right_tail h,tail]

theorem smoothClock_range : Set.range smoothClock = Ioo 0 1 := by
  have hm := strictMono_of_deriv_pos smoothClock_speed
  have eqL (t : ℝ) (h : t ≤ -5) : smoothClock t = longCutClock 5 t :=
    (smoothClock_left h).trans (longCutClock_left (by norm_num) h).symm
  have eqR (t : ℝ) (h : 5 ≤ t) : smoothClock t = longCutClock 5 t :=
    (smoothClock_right h).trans (longCutClock_right (by norm_num) h).symm
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    let a := min t (-5)
    let b := max t 5
    have h1 := (longCutClock_mem (R:=5) (by norm_num) a).1
    have h2 := (longCutClock_mem (R:=5) (by norm_num) b).2
    rw [← eqL a (min_le_right ..)] at h1
    rw [← eqR b (le_max_right ..)] at h2
    exact ⟨h1.trans_le (hm.monotone (min_le_left ..)),(hm.monotone (le_max_left ..)).trans_lt h2⟩
  · intro hy
    obtain ⟨t,ht'⟩ := longCutClock_surjective (R:=5) (by norm_num) ⟨y,hy⟩
    have ht : longCutClock 5 t = y := congrArg Subtype.val ht'
    let a := min t (-5)
    let b := max t 5
    have mono := (longCutClock_strictMono (R:=5) (by norm_num)).monotone
    have l : smoothClock a ≤ y := by rw [eqL a (min_le_right ..),← ht]; exact mono (min_le_left ..)
    have r : y ≤ smoothClock b := by rw [eqR b (le_max_right ..),← ht]; exact mono (le_max_left ..)
    obtain ⟨z,_,ez⟩ := intermediate_value_Icc ((min_le_left t (-5)).trans (le_max_left t 5)) smoothClock_smooth.continuous.continuousOn ⟨l,r⟩
    exact ⟨z,ez⟩
end
end KnotRemanence.PolygonRounding
