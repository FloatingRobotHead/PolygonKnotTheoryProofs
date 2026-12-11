import OrientedCut
namespace KnotRemanence.Oriented.Annular
open Set Filter Topology Real
open scoped ContDiff
noncomputable section

/-- Wrap a vertical strip once around an annulus, in the positive planar orientation. -/
def angle (x : ℝ) := π-2*π*x
def chart (p : ProjectionPlane) : ProjectionPlane :=
  (exp p.2 * cos (angle p.1), exp p.2 * sin (angle p.1))

theorem chart_smooth : ContDiff ℝ ∞ chart := by unfold chart angle; fun_prop

theorem chart_injective {p q : ProjectionPlane} (hp : p.1 ∈ Ico (0:ℝ) 1)
    (hq : q.1 ∈ Ico (0:ℝ) 1) (he : chart p = chart q) : p = q := by
  let z (u : ProjectionPlane) : ℂ := ⟨u.2,angle u.1⟩
  have arg {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : -π < angle x ∧ angle x ≤ π := by
    unfold angle
    constructor
    · nlinarith [mul_pos pi_pos (sub_pos.mpr hx.2)]
    · nlinarith [mul_nonneg pi_pos.le hx.1]
  have eq : Complex.exp (z p) = Complex.exp (z q) := by
    apply Complex.ext
    · simpa [Complex.exp_re,z,chart] using congrArg Prod.fst he
    · simpa [Complex.exp_im,z,chart] using congrArg Prod.snd he
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (arg hp).1 (arg hp).2 (arg hq).1 (arg hq).2 eq
  have ha : angle p.1 = angle q.1 := congrArg Complex.im h
  apply Prod.ext _ (congrArg Complex.re h)
  unfold angle at ha
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) pi_ne_zero) (sub_right_injective ha)

def tangent (p u : ProjectionPlane) : ProjectionPlane :=
  (exp p.2 * (cos (angle p.1)*u.2 + sin (angle p.1)*(2*π*u.1)),
   exp p.2 * (sin (angle p.1)*u.2 - cos (angle p.1)*(2*π*u.1)))

theorem chart_deriv {p : ℝ → ProjectionPlane} {t : ℝ} {u : ProjectionPlane}
    (h : HasDerivAt p u t) : HasDerivAt (chart ∘ p) (tangent (p t) u) t := by
  have hx : HasDerivAt (fun s => (p s).1) u.1 t := h.fst
  have hy : HasDerivAt (fun s => (p s).2) u.2 t := h.snd
  have ha := (hx.const_mul (2*π)).const_sub π
  have hc := hy.exp.mul ha.cos
  have hs := hy.exp.mul ha.sin
  apply (hc.prodMk hs).congr_deriv
  ext <;> simp [tangent,angle] <;> ring

theorem chart_det (p u v : ProjectionPlane) :
    pullPlaneDet (tangent p u) (tangent p v) =
      (2*π*(exp p.2)^2)*pullPlaneDet u v := by
  unfold tangent pullPlaneDet
  linear_combination (2*π*(exp p.2)^2*(u.1*v.2-u.2*v.1)) * Real.sin_sq_add_cos_sq (angle p.1)

theorem tangent_ne {p u : ProjectionPlane} (hu : u ≠ 0) : tangent p u ≠ 0 := by
  intro hz
  let v : ProjectionPlane := (-u.2,u.1)
  have eq := chart_det p u v
  rw [hz] at eq
  have hp : 0 < 2*π*(exp p.2)^2 := by positivity
  have zero : pullPlaneDet u v = 0 := (mul_eq_zero.mp
    (by simpa [pullPlaneDet] using eq.symm : (2*π*(exp p.2)^2)*pullPlaneDet u v=0)).resolve_left hp.ne'
  change u.1*u.1-u.2*(-u.2)=0 at zero
  apply hu
  have h1 : u.1 = 0 := by
    by_contra hn
    nlinarith [sq_nonneg u.2,sq_pos_of_ne_zero hn]
  have h2 : u.2 = 0 := by
    by_contra hn
    rw [h1] at zero
    nlinarith [sq_pos_of_ne_zero hn]
  exact Prod.ext h1 h2

theorem chart_axis_periodic : Function.Periodic (fun t : ℝ => chart (t,0)) 1 := by
  intro t
  have h : angle (t+1) = angle t - 2*π := by unfold angle; ring
  simp [chart,h,cos_sub_two_pi,sin_sub_two_pi]

def wrap {E : Type*} (q : ℝ → E) (t : ℝ) := q (Int.fract t)

theorem wrap_periodic {E : Type*} (q : ℝ → E) : Function.Periodic (wrap q) 1 :=
  fun t => congrArg q (Int.fract_add_one t)

theorem wrap_local {E : Type*} (q base : ℝ → E) (per : Function.Periodic base 1)
    (agree : ∀ u, u ≤ 1/4 ∨ 3/4 ≤ u → q u = base u) (t : ℝ) :
    wrap q =ᶠ[𝓝 t] fun s => q (s-(⌊t⌋:ℝ)) := by
  have local_eq {u : ℝ} (hu : u ∈ Ioo (-(1/8):ℝ) (1+1/8)) : wrap q u = q u := by
    rcases lt_or_ge u 0 with h|h
    · have hlow : ⌊u⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hu.1],by norm_num; exact h⟩
      rw [wrap,Int.fract,hlow]
      push_cast
      rw [sub_neg_eq_add,agree _ (Or.inr (by linarith [hu.1])),per,agree _ (Or.inl (by linarith))]
    · by_cases h' : u < 1
      · exact congrArg q (Int.fract_eq_self.mpr ⟨h,h'⟩)
      · have hhi : ⌊u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simpa using le_of_not_gt h',by norm_num; linarith [hu.2]⟩
        rw [wrap,Int.fract,hhi]
        push_cast
        rw [agree _ (Or.inl (by linarith [hu.2])),agree _ (Or.inr (by linarith))]
        simpa using (per (u-1)).symm
  have val : t-(⌊t⌋:ℝ) ∈ Ioo (-(1/8):ℝ) (1+1/8) := by
    constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]
  filter_upwards [(continuous_id.sub continuous_const).continuousAt
    (Ioo_mem_nhds val.1 val.2)] with s hs
  have f : wrap q (s-(⌊t⌋:ℝ)) = wrap q s := by simp [wrap]
  exact f.symm.trans (local_eq hs)

theorem wrap_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q base : ℝ → E} (hq : ContDiff ℝ ∞ q) (per : Function.Periodic base 1)
    (agree : ∀ u, u ≤ 1/4 ∨ 3/4 ≤ u → q u = base u) : ContDiff ℝ ∞ (wrap q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (hq.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (wrap_local q base per agree t)

end
end KnotRemanence.Oriented.Annular
