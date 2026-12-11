import TrexagonCompat
import RegularFanPath
import Mathlib.Analysis.Calculus.MeanValue

namespace Trefoil.Slide
open Set Metric
open scoped Topology NNReal
noncomputable section

theorem increment_shift_bound {V V' : ℝ → Space} {L R x y u : ℝ} {D : ℝ≥0}
    (derivative : ∀ z ∈ Icc L R, HasDerivAt V (V' z) z)
    (derivativeLip : LipschitzOnWith D V' (Icc L R))
    (hx : x ∈ Icc L R) (hy : y ∈ Icc L R)
    (hxu : x + u ∈ Icc L R) (hyu : y + u ∈ Icc L R) :
    ‖(V (y + u) - V y) - (V (x + u) - V x)‖ ≤
      (D : ℝ) * |u| * |y - x| := by
  let J := Icc (min x y) (max x y)
  have inside (z : ℝ) (hz : z ∈ J) : z ∈ Icc L R ∧ z + u ∈ Icc L R := by
    rcases le_total x y with xy | yx
    · change min x y ≤ z ∧ z ≤ max x y at hz
      rw [min_eq_left xy, max_eq_right xy] at hz
      constructor <;> constructor <;> linarith [hx.1, hy.2, hxu.1, hyu.2]
    · change min x y ≤ z ∧ z ≤ max x y at hz
      rw [min_eq_right yx, max_eq_left yx] at hz
      constructor <;> constructor <;> linarith [hy.1, hx.2, hyu.1, hxu.2]
  have deriv (z : ℝ) (hz : z ∈ J) :
      HasDerivWithinAt (fun z => V (z + u) - V z) (V' (z + u) - V' z) J z := by
    have shift := (derivative (z + u) (inside z hz).2).scomp z ((hasDerivAt_id z).add_const u)
    simpa using! (shift.sub (derivative z (inside z hz).1)).hasDerivWithinAt
  have bound (z : ℝ) (hz : z ∈ J) : ‖V' (z + u) - V' z‖ ≤ (D : ℝ) * |u| := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using!
      derivativeLip.dist_le_mul (z + u) (inside z hz).2 z (inside z hz).1
  have estimate := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound
    (convex_Icc ..) (show x ∈ J from ⟨min_le_left .., le_max_left ..⟩)
    (show y ∈ J from ⟨min_le_right .., le_max_right ..⟩)
  simpa only [Real.norm_eq_abs] using! estimate

theorem scaled_increment_bound {U : Set Space} {V V' : ℝ → Space}
    {h k w : Space → ℝ} {L R ε : ℝ} {D M Ch Ck Cw K : ℝ≥0}
    (derivative : ∀ z ∈ Icc L R, HasDerivAt V (V' z) z)
    (derivativeLip : LipschitzOnWith D V' (Icc L R))
    (derivativeBound : ∀ z ∈ Icc L R, ‖V' z‖ ≤ M)
    (hLip : LipschitzOnWith Ch h U) (kLip : LipschitzOnWith Ck k U)
    (wLip : LipschitzOnWith Cw w U)
    (kBound : ∀ x ∈ U, |k x| ≤ K) (wBound : ∀ x ∈ U, |w x| ≤ 1)
    (base : ∀ x ∈ U, h x ∈ Icc L R)
    (shifted : ∀ x ∈ U, ∀ y ∈ U, h x + ε * w y ∈ Icc L R)
    {x y : Space} (hx : x ∈ U) (hy : y ∈ U) :
    ‖k y • (V (h y + ε * w y) - V (h y)) -
      k x • (V (h x + ε * w x) - V (h x))‖ ≤
      |ε| * ((K : ℝ) * ((D : ℝ) * Ch + (M : ℝ) * Cw) + (Ck : ℝ) * M) * dist x y := by
  have values {a b : ℝ} (ha : a ∈ Icc L R) (hb : b ∈ Icc L R) :
      ‖V b - V a‖ ≤ (M : ℝ) * |b - a| := by
    have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (derivative z hz).hasDerivWithinAt) derivativeBound (convex_Icc ..) ha hb
    simpa only [Real.norm_eq_abs] using! e
  let v (z : Space) := V (h z + ε * w z) - V (h z)
  have stepBound (z : Space) (hz : z ∈ U) : |ε * w z| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (wBound z hz)
  have vBound (z : Space) (hz : z ∈ U) : ‖v z‖ ≤ (M : ℝ) * |ε| := by
    have e := values (base z hz) (shifted z hz z hz)
    simp only [add_sub_cancel_left] at e
    exact e.trans (mul_le_mul_of_nonneg_left (stepBound z hz) M.coe_nonneg)
  have angleDiff : |h y - h x| ≤ (Ch : ℝ) * dist x y := by
    simpa only [Real.dist_eq, abs_sub_comm] using! hLip.dist_le_mul x hx y hy
  have weightDiff : |w y - w x| ≤ (Cw : ℝ) * dist x y := by
    simpa only [Real.dist_eq, abs_sub_comm] using! wLip.dist_le_mul x hx y hy
  have scaleDiff : |k y - k x| ≤ (Ck : ℝ) * dist x y := by
    simpa only [Real.dist_eq, abs_sub_comm] using! kLip.dist_le_mul x hx y hy
  have first := increment_shift_bound derivative derivativeLip
    (base x hx) (base y hy) (shifted x hx y hy) (shifted y hy y hy)
  have firstBound :
      ‖(V (h y + ε * w y) - V (h y)) -
        (V (h x + ε * w y) - V (h x))‖ ≤
      (D : ℝ) * |ε| * ((Ch : ℝ) * dist x y) := by
    apply first.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (stepBound y hy) D.coe_nonneg)
      angleDiff (abs_nonneg _) (mul_nonneg D.coe_nonneg (abs_nonneg _))
  have second := values (shifted x hx x hx) (shifted x hx y hy)
  have difference : (h x + ε * w y) - (h x + ε * w x) = ε * (w y - w x) := by ring
  rw [difference, abs_mul] at second
  have secondBound : ‖V (h x + ε * w y) - V (h x + ε * w x)‖ ≤
      (M : ℝ) * (|ε| * ((Cw : ℝ) * dist x y)) :=
    second.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left weightDiff (abs_nonneg _)) M.coe_nonneg)
  have incrementDiff : ‖v y - v x‖ ≤
      |ε| * ((D : ℝ) * Ch + (M : ℝ) * Cw) * dist x y := by
    have eq : v y - v x =
        ((V (h y + ε * w y) - V (h y)) - (V (h x + ε * w y) - V (h x))) +
          (V (h x + ε * w y) - V (h x + ε * w x)) := by dsimp [v]; abel
    rw [eq]
    apply (norm_add_le _ _).trans
    apply (add_le_add firstBound secondBound).trans_eq
    ring
  have equation : k y • v y - k x • v x =
      k y • (v y - v x) + (k y - k x) • v x := by module
  change ‖k y • v y - k x • v x‖ ≤ _
  rw [equation]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  apply (add_le_add
    (mul_le_mul (kBound y hy) incrementDiff (norm_nonneg _) K.coe_nonneg)
    (mul_le_mul scaleDiff (vBound x hx) (norm_nonneg _)
      (mul_nonneg Ck.coe_nonneg dist_nonneg))).trans_eq
  ring

theorem masked_displacement_formula (F : Fan) (L R c d δ : ℝ) (x : Space) :
    F.move x (bend L R c (c + limitWeight (F.scale x) (F.err x) δ * (d - c)) (F.angle x)) - x =
      F.scale x • (F.V (F.angle x + (d - c) *
        (limitWeight (F.scale x) (F.err x) δ *
          max 0 (min ((F.angle x - L) / (c - L)) ((R - F.angle x) / (R - c))))) -
        F.V (F.angle x)) := by
  unfold Fan.move bend
  rw [add_sub_cancel_left]
  congr 2
  congr 1
  ring

end
end Trefoil.Slide
