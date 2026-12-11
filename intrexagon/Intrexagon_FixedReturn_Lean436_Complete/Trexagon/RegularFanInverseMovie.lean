import TrexagonCompat
import RegularFanBiSmall

namespace Trefoil.Slide.SourceFan
open Set Filter Metric
open scoped Topology NNReal BigOperators
noncomputable section
variable {K : AnalyticKnot} {a b : ℝ}

theorem marked_movie_fixing_exterior_inverse_small_fixed {n : ℕ} (F : SourceFan K a b)
    (ordinary : deriv F.h b ≠ 0) (q : Fin n → ℝ) (qn : ∀ j, q j ≠ 0)
    :
    ∃ radius : Fin n → ℝ, (∀ j, 0 < radius j) ∧
      ∀ (S : Set Space) (δ : ℝ), 0 < δ →
      (∀ x ∈ S, F.D (x-F.O) ≠ 0 → |F.angle x-F.h b| < δ →
        |F.scale x-clipScale (F.scale x)| < δ → ‖F.err x‖ < δ → False) →
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ path : C(Time,ℝ), (∀ u, dist (path u) b < η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ u x, x ∈ S → H u x=x) ∧
        (∀ u, H u '' (K.curve '' Icc F.l (path 0)) = K.curve '' Icc F.l (path u)) ∧
        (∀ u k, k ∈ Icc (0:ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k) =
            edge (K.curve a) (K.curve (path u)) k) ∧
        ∀ j, ∃ c : ℝ≥0, (c:ℝ) < ε ∧ ∀ u,
          LipschitzOnWith c (fun x => H u x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j)) ∧
          LipschitzOnWith c (fun x => (H u).symm x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j/8)) ∧
          ∀ x ∈ ball (F.O+q j • F.V (F.h b)) (radius j/8),
            ‖(H u).symm x-x‖ < ε := by
  classical
  obtain ⟨radius,positive,allMovies⟩ :=
    F.marked_movie_fixing_exterior_small_center_fixed ordinary q qn
  refine ⟨radius,positive,?_⟩
  intro S δ δpos clear ε εpos
  have movies := allMovies S δ δpos clear
  let D : ℝ := 1+∑ j, radius j
  have Dlarge : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => (positive j).le))
  have Dpos : 0 < D := zero_lt_one.trans_le Dlarge
  have radiusBound (j : Fin n) : radius j+1 ≤ D := by
    have sumBound : radius j ≤ ∑ k, radius k := Finset.single_le_sum
      (fun k _ => (positive k).le) (Finset.mem_univ j)
    dsimp [D]
    linarith
  let κ : ℝ := min (1/4) (ε/(4*D))
  have κpos : 0 < κ := lt_min (by norm_num) (div_pos εpos (by positivity))
  have κquarter : κ ≤ 1/4 := min_le_left ..
  have κbound : κ*(4*D) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨η,ηpos,movie⟩ := movies κ κpos
  refine ⟨η,ηpos,?_⟩
  intro path close
  obtain ⟨H,cf,ci,zero,fixed,cap,chord,estimates⟩ := movie path close
  refine ⟨H,cf,ci,zero,fixed,cap,chord,?_⟩
  intro j
  obtain ⟨c,small,estimate⟩ := estimates j
  have cquarter : (c:ℝ) < 1/4 := small.trans_le κquarter
  have chalf : c < 1/2 := by exact_mod_cast (show (c:ℝ)<1/2 by linarith)
  have cone : c < 1 := by exact_mod_cast (show (c:ℝ)<1 by linarith)
  have twice : (2*c:ℝ≥0) < Real.toNNReal ε := by
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ εpos.le]
    change 2*(c:ℝ)<ε
    nlinarith [mul_nonneg κpos.le (sub_nonneg.mpr Dlarge)]
  refine ⟨2*c,?_,?_⟩
  · simpa only [Real.coe_toNNReal _ εpos.le] using! (NNReal.coe_lt_coe.mpr twice)
  intro u
  obtain ⟨lip,center,centerSmall⟩ := estimate u
  have inverseBound : c/(1-c) ≤ 2*c := by
    apply (div_le_iff₀ (tsub_pos_iff_lt.mpr cone)).mpr
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul,NNReal.coe_sub cone.le]
    change (c:ℝ) ≤ (2*(c:ℝ))*(1-(c:ℝ))
    nlinarith [c.coe_nonneg]
  refine ⟨?_,?_,?_⟩
  · apply lipschitzOnWith_iff_restrict.mpr
    apply lip.to_restrict.weaken
    exact le_mul_of_one_le_left (show (0:ℝ≥0) ≤ c from zero_le) (by norm_num)
  · apply lipschitzOnWith_iff_restrict.mpr
    exact (inverse_displacement_on_fixed_ball (H u) (positive j) chalf lip center).to_restrict.weaken inverseBound
  · intro x hx
    have bound := inverse_displacement_bound_on_fixed_ball (H u) (positive j) chalf lip center hx
    have strict : (c:ℝ)*radius j+
        ‖H u (F.O+q j • F.V (F.h b))-(F.O+q j • F.V (F.h b))‖ < κ*(radius j+1) := by
      nlinarith [mul_pos (sub_pos.mpr small) (positive j)]
    have finalBound : κ*(radius j+1) ≤ κ*D :=
      mul_le_mul_of_nonneg_left (radiusBound j) κpos.le
    exact ((bound.trans_lt strict).trans_le finalBound).trans (by nlinarith)

theorem marked_movie_fixing_exterior_inverse_small {n : ℕ} (F : SourceFan K a b)
    (ordinary : deriv F.h b ≠ 0) (q : Fin n → ℝ) (qn : ∀ j, q j ≠ 0)
    (S : Set Space) {δ : ℝ} (δpos : 0 < δ)
    (clear : ∀ x ∈ S, F.D (x-F.O) ≠ 0 → |F.angle x-F.h b| < δ →
      |F.scale x-clipScale (F.scale x)| < δ → ‖F.err x‖ < δ → False) :
    ∃ radius : Fin n → ℝ, (∀ j, 0 < radius j) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ path : C(Time,ℝ), (∀ u, dist (path u) b < η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ u x, x ∈ S → H u x=x) ∧
        (∀ u, H u '' (K.curve '' Icc F.l (path 0)) = K.curve '' Icc F.l (path u)) ∧
        (∀ u k, k ∈ Icc (0:ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k) =
            edge (K.curve a) (K.curve (path u)) k) ∧
        ∀ j, ∃ c : ℝ≥0, (c:ℝ) < ε ∧ ∀ u,
          LipschitzOnWith c (fun x => H u x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j)) ∧
          LipschitzOnWith c (fun x => (H u).symm x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j/8)) ∧
          ∀ x ∈ ball (F.O+q j • F.V (F.h b)) (radius j/8),
            ‖(H u).symm x-x‖ < ε := by
  obtain ⟨radius,positive,movie⟩ := F.marked_movie_fixing_exterior_inverse_small_fixed ordinary q qn
  exact ⟨radius,positive,movie S δ δpos clear⟩

end
end Trefoil.Slide.SourceFan
