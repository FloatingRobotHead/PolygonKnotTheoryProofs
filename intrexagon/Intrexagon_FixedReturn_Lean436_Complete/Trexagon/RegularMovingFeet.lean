import TrexagonCompat
import MarkedChordSlide
import RegularFanPath

namespace Trefoil
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem small_displacement_path {d : Time → Space → Space} {c : ℝ≥0}
    (small : c < 1) (lip : ∀ t, LipschitzWith c (d t))
    (continuous : Continuous (fun z : Time × Space => d z.1 z.2))
    (zero : ∀ x, d 0 x = 0) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧ ∀ t x, H t x = x + d t x := by
  let f (z : Time × Space) (x : Space) := z.2 - d z.1 x
  have contraction (z : Time × Space) : ContractingWith c (f z) := by
    refine ⟨small, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simpa [f, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using! (lip z.1).dist_le_mul x y
  let inverse (z : Time × Space) := (contraction z).fixedPoint (f z)
  have fixed (z : Time × Space) : f z (inverse z) = inverse z :=
    (contraction z).fixedPoint_isFixedPt.eq
  have inverseContinuous : Continuous inverse := by
    apply continuous_fixed f contraction
    intro x
    exact continuous_snd.sub (continuous.comp (continuous_fst.prodMk continuous_const))
  have forwardContinuous : Continuous (fun z : Time × Space => z.2 + d z.1 z.2) :=
    continuous_snd.add continuous
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := fun x => x + d t x
    invFun := fun y => inverse (t, y)
    left_inv := fun x => ((contraction (t, x + d t x)).fixedPoint_unique
      (x := x) (by simp [f, Function.IsFixedPt])).symm
    right_inv := fun y => by
      have eq := fixed (t, y)
      change y - d t (inverse (t, y)) = inverse (t, y) at eq
      exact (eq_add_of_sub_eq eq).symm
    continuous_toFun := forwardContinuous.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := inverseContinuous.comp (continuous_const.prodMk continuous_id) }
  exact ⟨H, forwardContinuous, inverseContinuous, fun x => by change x + d 0 x = x; rw [zero, add_zero],
    fun _ _ => rfl⟩

namespace Tangle

private theorem chord_distance (A B : Space) (u v : ℝ) :
    dist (edge A B u) (edge A B v) = |u - v| * ‖B - A‖ := by
  rw [dist_eq_norm, show edge A B u - edge A B v = (u - v) • (B - A) by unfold edge; module,
    norm_smul, Real.norm_eq_abs]

theorem moving_chord_foot (A : Space) (B : C(Time, Space)) (d : C(Time, ℝ))
    {c h : ℝ} (hp : 0 < h) (distinct : ∀ t, A ≠ B t)
    (near : ∀ t, |d t - c| ≤ h / 2) (start : d 0 = c) :
    ∃ (H : Time → Space ≃ₜ Space) (f : Time → ℝ → ℝ),
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t x, h * ‖B t - A‖ ≤ dist x (edge A (B t) c) → H t x = x) ∧
      (∀ t, Continuous (f t) ∧ StrictMono (f t)) ∧
      (∀ t, f t c = d t) ∧
      (∀ t u, h ≤ |u - c| → f t u = u) ∧
      ∀ t u, H t (edge A (B t) u) = edge A (B t) (f t u) := by
  let R (t : Time) := h * ‖B t - A‖
  have normPositive (t : Time) : 0 < ‖B t - A‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (distinct t).symm)
  have positive (t : Time) : 0 < R t := mul_pos hp (normPositive t)
  let P (t : Time) := edge A (B t) c
  let w (t : Time) (x : Space) := max (R t - dist x (P t)) 0
  let V (t : Time) := ((d t - c) / R t) • (B t - A)
  have weightLip (t : Time) : LipschitzWith 1 (w t) := by
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_dist_sub_le x y _
  have vectorSmall (t : Time) : ‖V t‖ ≤ 1 / 2 := by
    change ‖((d t - c) / R t) • (B t - A)‖ ≤ 1 / 2
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (positive t),
      div_mul_eq_mul_div, div_le_iff₀ (positive t)]
    change _ ≤ 1 / 2 * (h * ‖B t - A‖)
    nlinarith [mul_le_mul_of_nonneg_right (near t) (normPositive t).le]
  have displacementLip (t : Time) : LipschitzWith (1 / 2) (fun x => w t x • V t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    have weightBound : dist (w t x) (w t y) ≤ dist x y := by simpa using! (weightLip t).dist_le_mul x y
    exact (mul_le_mul weightBound (vectorSmall t) (norm_nonneg _) dist_nonneg).trans_eq (by norm_num; ring)
  have continuousDisplacement : Continuous (fun z : Time × Space => w z.1 z.2 • V z.1) := by
    have radiusContinuous : Continuous R := continuous_const.mul (B.continuous.sub continuous_const).norm
    have vectorContinuous : Continuous V :=
      ((d.continuous.sub continuous_const).div radiusContinuous
        (fun t => (positive t).ne')).smul (B.continuous.sub continuous_const)
    have weightContinuous : Continuous (fun z : Time × Space => w z.1 z.2) := by
      dsimp [w, P, edge]
      exact ((radiusContinuous.comp continuous_fst).sub
        (continuous_snd.dist (by fun_prop))).max continuous_const
    exact weightContinuous.smul (vectorContinuous.comp continuous_fst)
  have zero (x : Space) : w 0 x • V 0 = 0 := by simp [V, start]
  obtain ⟨H, forward, inverse, identity, action⟩ := small_displacement_path
    (show (1 / 2 : ℝ≥0) < 1 by apply NNReal.coe_lt_coe.mp; norm_num)
    displacementLip continuousDisplacement zero
  let f (t : Time) (u : ℝ) := u + w t (edge A (B t) u) * ((d t - c) / R t)
  have onLine (t : Time) (u : ℝ) : H t (edge A (B t) u) = edge A (B t) (f t u) := by
    rw [action]
    dsimp [f, V]
    unfold edge
    module
  have cont (t : Time) : Continuous (f t) := by
    have cw := (weightLip t).continuous
    dsimp [f, edge]
    fun_prop
  have outside (t : Time) (u : ℝ) (hu : h ≤ |u - c|) : f t u = u := by
    have far : R t ≤ dist (edge A (B t) u) (P t) := by
      rw [chord_distance]
      exact mul_le_mul_of_nonneg_right hu (normPositive t).le
    simp [f, w, max_eq_right (sub_nonpos.mpr far)]
  have monotone (t : Time) : StrictMono (f t) := by
    have injective : Function.Injective (f t) := by
      intro u v eq
      apply chord_parameter_injective (distinct t)
      apply (H t).injective
      rw [onLine, onLine, eq]
    rcases (cont t).strictMono_of_inj injective with mono | anti
    · exact mono
    · have lo : f t (c - h) = c - h := outside t _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hp])
      have hi : f t (c + h) = c + h := outside t _ (by rw [add_sub_cancel_left, abs_of_pos hp])
      have bad := anti (show c - h < c + h by linarith)
      linarith
  refine ⟨H, f, forward, inverse, identity, ?_, fun t => ⟨cont t, monotone t⟩, ?_, outside, onLine⟩
  · intro t x hx
    change R t ≤ dist x (P t) at hx
    simp [action, w, max_eq_right (sub_nonpos.mpr hx)]
  · intro t
    dsimp [f, w, P]
    rw [dist_self, sub_zero, max_eq_left (positive t).le]
    field_simp [(positive t).ne'] <;> ring

end Tangle
end
end Trefoil
