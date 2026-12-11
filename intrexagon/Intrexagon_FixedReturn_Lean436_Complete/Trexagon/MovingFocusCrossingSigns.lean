import TrexagonCompat
import MovingFocus
import FocalProjection
import Trefoil.TangleWinding

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

theorem quadratic_outer_height_bound {w : ℝ → ℝ}
    (aw : AnalyticAt ℝ w 0) (ord : aw.order=2) :
    ∃ D>0, ∀ᶠ Y in 𝓝 (0:ℝ), |w Y|≤D*Y^2 := by
  obtain ⟨g,ag,_,factor⟩ := aw.order_eq_nat_iff (n:=2) |>.mp ord
  let D := |g 0|+1
  have positive : 0<D := by dsimp [D]; positivity
  have bounded : ∀ᶠ Y in 𝓝 (0:ℝ), |g Y|<D :=
    ag.continuousAt.tendsto.abs.eventually_lt_const (by dsimp [D]; linarith)
  refine ⟨D,positive,?_⟩
  filter_upwards [factor,bounded] with Y f bound
  rw [f,smul_eq_mul,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg Y)]
  nlinarith [sq_nonneg Y]

theorem projected_outer_height_quartic {x y d w : ℝ → ℝ}
    (hx : ContinuousAt x 0) (hd : ContinuousAt d 0)
    (xn : x 0≠0) (dn : d 0≠0)
    (hy : AnalyticAt ℝ y 0) (yord : hy.order=2)
    (aw : AnalyticAt ℝ w 0) (word : aw.order=2) :
    ∃ C>0, ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0),
      x q.1*q.2=d q.2*y q.1 → |w q.2|≤C*q.1^4 := by
  obtain ⟨k,kn,crossings⟩ := quadratic_projected_crossing hx hd xn dn hy yord
  obtain ⟨D,Dpos,outerBound⟩ := quadratic_outer_height_bound aw word
  have high := (continuous_snd.tendsto ((0,0) : ℝ × ℝ)).eventually outerBound
  refine ⟨D*(2*|k|)^2,mul_pos Dpos (sq_pos_of_ne_zero (by
    exact mul_ne_zero (by norm_num) (abs_ne_zero.mpr kn))),?_⟩
  filter_upwards [crossings,high] with q crosses bound
  intro coincidence
  have size := (crosses coincidence).2.1
  have squared : q.2^2 ≤ (2*|k|)^2*q.1^4 := by
    have sides : 0≤(2*|k|)*q.1^2 := by positivity
    have square := (sq_le_sq₀ (abs_nonneg q.2) sides).mpr size
    nlinarith [sq_abs q.2]
  calc |w q.2| ≤ D*q.2^2 := bound
       _ ≤ D*((2*|k|)^2*q.1^4) := mul_le_mul_of_nonneg_left squared Dpos.le
       _ = (D*(2*|k|)^2)*q.1^4 := by ring

theorem projected_crossings_preserve_height_sign
    {x y d z : ℝ → ℝ} {b D : ℝ}
    (hx : ContinuousAt x 0) (hd : ContinuousAt d 0)
    (xn : x 0 ≠ 0) (dn : d 0 ≠ 0)
    (hy : AnalyticAt ℝ y 0) (ord : hy.order = 2)
    (hb : 0 < b) (hD : 0 ≤ D)
    (jet : Tendsto (fun s => z s / s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0),
      x q.1 * q.2 = d q.2 * y q.1 → q.1 ≠ 0 →
      (|k| / 2) * q.1^2 ≤ |q.2| ∧ |q.2| ≤ (2*|k|)*q.1^2 ∧
      0 < k*q.2 ∧ ∀ Z δ : ℝ,
        |Z| ≤ D*q.2^2 → 0 ≤ δ →
        0 < q.1 * (z q.1 + δ*q.1 - Z) := by
  obtain ⟨k,kn,cross⟩ := quadratic_projected_crossing hx hd xn dn hy ord
  have hC : 0 ≤ 2*|k| := by positivity
  have heights := regularized_height_sign z hb hC hD jet
  have all : ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → ∀ Y Z δ : ℝ,
      |Y| ≤ (2*|k|)*s^2 → |Z| ≤ D*Y^2 → 0 ≤ δ →
      0 < s * (z s + δ*s - Z) := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using!
      eventually_nhdsWithin_iff.mp heights
  have first := (continuous_fst.tendsto ((0,0) : ℝ × ℝ)).eventually all
  refine ⟨k,kn,?_⟩
  filter_upwards [cross,first] with q hc hh
  intro coincides nonzero
  obtain ⟨lo,hi,sgn⟩ := hc coincides
  exact ⟨lo,hi,sgn nonzero,fun Z δ bound δpos =>
    hh nonzero q.2 Z δ hi bound δpos⟩

theorem uniform_focal_crossing_rectangle
    {x y d z : ℝ → ℝ} {b D : ℝ}
    (hx : ContinuousAt x 0) (hd : ContinuousAt d 0)
    (xn : x 0 ≠ 0) (dn : d 0 ≠ 0)
    (hy : AnalyticAt ℝ y 0) (ord : hy.order = 2)
    (hb : 0 < b) (hD : 0 ≤ D)
    (jet : Tendsto (fun s => z s / s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∃ r > 0, ∀ s Y Z δ : ℝ,
      |s| < r → |Y| < r → s ≠ 0 →
      x s * Y = d Y * y s → |Z| ≤ D*Y^2 → 0 ≤ δ →
      (0 < s * (z s + δ*s - Z)) ∧
      (0 < z s + δ*s - Z ↔ 0 < s) ∧
      (z s + δ*s - Z < 0 ↔ s < 0) := by
  obtain ⟨k,_,near⟩ := projected_crossings_preserve_height_sign
    hx hd xn dn hy ord hb hD jet
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r,rp,?_⟩
  intro s Y Z δ hs hY sn cross bound δpos
  have qnear : (s,Y) ∈ ball ((0,0) : ℝ × ℝ) r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
      sub_zero, max_lt_iff] using And.intro hs hY
  have sign := (inside qnear cross sn).2.2.2 Z δ bound δpos
  refine ⟨sign,?_,?_⟩
  · constructor
    · intro positive
      exact (mul_pos_iff.mp sign).elim And.left (fun h => (not_lt_of_ge positive.le h.2).elim)
    · intro positive
      exact (mul_pos_iff.mp sign).elim And.right (fun h => (not_lt_of_ge positive.le h.1).elim)
  · constructor
    · intro negative
      exact (mul_pos_iff.mp sign).elim (fun h => (not_lt_of_ge negative.le h.2).elim) And.left
    · intro negative
      exact (mul_pos_iff.mp sign).elim (fun h => (not_lt_of_ge negative.le h.1).elim) And.right

theorem signed_regularization_relative
    (p q P Q : C(Time,ℂ)) (parameter : Time → ℝ)
    (inside : ∀ v, max (max ‖p v‖ ‖q v‖) (max ‖P v‖ ‖Q v‖) < 1)
    (ends : ∀ v ∈ ({0,1} : Set Time), p v = P v ∧ q v = Q v)
    (same_projection : ∀ v, (Q v-P v).re = (q v-p v).re)
    (crossing_sign : ∀ v, (q v-p v).re = 0 →
      0 < parameter v * (q v-p v).im)
    (correction_sign : ∀ v,
      0 ≤ parameter v * ((Q v-P v).im - (q v-p v).im)) :
    Tangle.Relative p q P Q {0,1} := by
  apply Tangle.same_crossing_chart p q P Q {0,1} inside ends
  intro v
  rcases lt_trichotomy (q v-p v).re 0 with neg|zero|pos
  · exact Or.inr (Or.inl ⟨neg,by rw [same_projection]; exact neg⟩)
  · have old := crossing_sign v zero
    have new : 0 < parameter v * (Q v-P v).im := by
      nlinarith [correction_sign v]
    rcases mul_pos_iff.mp old with positive|negative
    · have qpos : 0 < (Q v-P v).im :=
        (mul_pos_iff.mp new).elim And.right
          (fun h => (not_lt_of_ge positive.1.le h.1).elim)
      exact Or.inr (Or.inr (Or.inl ⟨positive.2,qpos⟩))
    · have qneg : (Q v-P v).im < 0 :=
        (mul_pos_iff.mp new).elim
          (fun h => (not_lt_of_ge negative.1.le h.1).elim) And.right
      exact Or.inr (Or.inr (Or.inr ⟨negative.2,qneg⟩))
  · exact Or.inl ⟨pos,by rw [same_projection]; exact pos⟩

theorem nonnegative_linear_regularization_relative
    (p q P Q : C(Time,ℂ)) (parameter taper : Time → ℝ) {δ : ℝ}
    (δnon : 0 ≤ δ) (taper_nonneg : ∀ v, 0 ≤ taper v)
    (inside : ∀ v, max (max ‖p v‖ ‖q v‖) (max ‖P v‖ ‖Q v‖) < 1)
    (ends : ∀ v ∈ ({0,1} : Set Time), p v = P v ∧ q v = Q v)
    (same_projection : ∀ v, (Q v-P v).re = (q v-p v).re)
    (crossing_sign : ∀ v, (q v-p v).re = 0 →
      0 < parameter v * (q v-p v).im)
    (height_formula : ∀ v,
      (Q v-P v).im - (q v-p v).im = δ * taper v * parameter v) :
    Tangle.Relative p q P Q {0,1} := by
  apply signed_regularization_relative p q P Q parameter inside ends
    same_projection crossing_sign
  intro v
  rw [height_formula]
  have h := mul_nonneg (mul_nonneg δnon (taper_nonneg v)) (sq_nonneg (parameter v))
  nlinarith

end Trefoil.MovingFocus
