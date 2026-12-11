import IsolatedStrip
import SmoothChordPull
import Mathlib.Analysis.SpecialFunctions.Sigmoid
namespace KnotRemanence.Oriented.EdgeStrip
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- Compress the longitudinal coordinate of the normalized pull so its
whole image stays in an arbitrarily small collar of the original edge. -/
structure Scale (a b w : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  increasing : StrictMono f
  positive_deriv : ∀ x, 0 < deriv f x
  range_bound : ∀ x, a-w < f x ∧ f x < b+w
  start : f (-(1/16)) = a
  chord : f 0 = b

theorem make_scale {a b w : ℝ} (hab : a < b) (hw : 0 < w) : Nonempty (Scale a b w) := by
  let l := a-w
  let D := b+w-l
  have dp : 0 < D := by dsimp [D,l]; linarith
  have in01 (v : ℝ) (lo : l<v) (hi : v<b+w) : (v-l)/D ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr lo) dp,(div_lt_one dp).mpr (by dsimp [D]; linarith)⟩
  have ha := in01 a (by dsimp [l]; linarith) (by linarith)
  have hb := in01 b (by dsimp [l]; linarith) (by linarith)
  obtain ⟨u,hu⟩ := Real.range_sigmoid.ge ha
  obtain ⟨v,hv⟩ := Real.range_sigmoid.ge hb
  have uv : u<v := Real.sigmoid_strictMono.lt_iff_lt.mp (hu ▸ hv ▸ (by
    apply div_lt_div_of_pos_right _ dp; linarith : (a-l)/D < (b-l)/D))
  let c := 16*(v-u)
  have cp : 0 < c := by dsimp [c]; linarith
  let F (x : ℝ) := l + D*Real.sigmoid (v+c*x)
  have slope (x : ℝ) : HasDerivAt F (D*(Real.sigmoid (v+c*x)*(1-Real.sigmoid (v+c*x))*c)) x := by
    have inner : HasDerivAt (fun t : ℝ => v+c*t) c x := by
      convert (hasDerivAt_const x v).add ((hasDerivAt_id x).const_mul c) using 1
      · rfl
      · simp
    exact (((Real.hasDerivAt_sigmoid _).comp x inner).const_mul D).const_add l
  refine ⟨⟨F,contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.add (contDiff_const.mul contDiff_id)))),fun x y h => ?_,fun x => ?_,fun x => ?_,?_,?_⟩⟩
  · dsimp only [F]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.sigmoid_strictMono (by nlinarith)) dp) _
  · rw [(slope x).deriv]
    exact mul_pos dp (mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))) cp)
  · have p := mul_pos dp (Real.sigmoid_pos (v+c*x))
    have q := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one (v+c*x)) dp
    change l < l+D*_ ∧ l+D*_ < b+w
    constructor <;> dsimp [D,l] at * <;> linarith
  · dsimp only [F]; rw [show v+c*(-(1/16))=u by unfold c; ring,hu]
    field_simp; ring
  · dsimp only [F]; rw [mul_zero,add_zero,hv]
    field_simp; ring

/-- Longitudinal position of the moved strand. -/
def pushed {a b w : ℝ} (L : Scale a b w) (ρ t : ℝ) :=
  L.f (SmoothPull.strand 0 1 (t/ρ) 0)

theorem pushed_smooth {a b w : ℝ} (L : Scale a b w) (ρ : ℝ) : ContDiff ℝ ∞ (pushed L ρ) := by
  exact L.smooth.comp (((contDiff_pi.mp (SmoothPull.strand_smooth 0 1)) 0).comp (contDiff_id.div_const _))

theorem pushed_off {a b w ρ t : ℝ} (L : Scale a b w) (hr : 0 < ρ) (h : ρ ≤ |t|) :
    pushed L ρ t = a := by
  have hw : 1 ≤ |t/ρ| := by rw [abs_div,abs_of_pos hr]; exact (one_le_div hr).mpr h
  simpa [pushed,SmoothPull.strand,SmoothPull.weight_outside hw] using L.start

theorem pushed_center {a b w : ℝ} (L : Scale a b w) (ρ : ℝ) :
    pushed L ρ 0 = L.f (1/16) := by
  have hw : SmoothPull.weight 0 = 1 := by
    unfold SmoothPull.weight
    have eq (b : ContDiffBump (0:ℝ)) : b 0 = 1 := b.one_of_mem_closedBall (by simp [b.rIn_pos.le])
    rw [eq]; norm_num
  norm_num [pushed,SmoothPull.strand,hw]

theorem pushed_crossings {a b w ρ : ℝ} (L : Scale a b w) (hr : 0 < ρ) (t : ℝ) :
    pushed L ρ t = b ↔ t = -(ρ/2) ∨ t = ρ/2 := by
  change L.f (-(1/16)+1/8*SmoothPull.weight (t/ρ)) = b ↔ _
  conv_lhs => rhs; rw [← L.chord]
  rw [L.increasing.injective.eq_iff]
  have z (x : ℝ) : -(1/16)+(1/8)*x = (0:ℝ) ↔ x = 1/2 := by constructor <;> intro h <;> linarith
  rw [z,SmoothPull.crossing_roots]
  constructor
  · rintro (h|h)
    · left; have := (div_eq_iff hr.ne').mp h; linarith
    · right; have := (div_eq_iff hr.ne').mp h; linarith
  · rintro (rfl|rfl)
    · left; field_simp
    · right; field_simp

theorem pushed_transverse {a b w ρ : ℝ} (L : Scale a b w) (hr : 0 < ρ) :
    0 < deriv (pushed L ρ) (-(ρ/2)) ∧ deriv (pushed L ρ) (ρ/2) < 0 := by
  have s (x : ℝ) : HasDerivAt (fun t : ℝ => t/ρ) (1/ρ) x := (hasDerivAt_id x).div_const ρ
  have first := SmoothPull.crossing_slopes.1.comp_of_eq (-(ρ/2)) (s _) (by field_simp)
  have last := SmoothPull.crossing_slopes.2.comp_of_eq (ρ/2) (s _) (by field_simp)
  constructor
  · have res := (L.smooth.differentiable (by simp) _).hasDerivAt.comp _ first
    change 0 < deriv (L.f ∘ _) _
    dsimp [Function.comp_def] at res ⊢
    rw [res.deriv]
    exact mul_pos (L.positive_deriv _) (mul_pos (by norm_num) (one_div_pos.mpr hr))
  · have res := (L.smooth.differentiable (by simp) _).hasDerivAt.comp _ last
    change deriv (L.f ∘ _) _ < 0
    dsimp [Function.comp_def] at res ⊢
    rw [res.deriv]
    exact mul_neg_of_pos_of_neg (L.positive_deriv _) (mul_neg_of_neg_of_pos (by norm_num) (one_div_pos.mpr hr))

end
end KnotRemanence.Oriented.EdgeStrip
