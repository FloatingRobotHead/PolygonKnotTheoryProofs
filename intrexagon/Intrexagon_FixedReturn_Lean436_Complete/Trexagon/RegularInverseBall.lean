import TrexagonCompat
import RegularInverseDisplacement
import Mathlib.Topology.MetricSpace.Contracting

namespace Trefoil
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem small_displacement_image_contains_ball (F : Space → Space) {x : Space} {R : ℝ}
    {c : ℝ≥0} (positive : 0 < R) (small : c < 1/2)
    (lip : LipschitzOnWith c (fun y => F y-y) (ball x R))
    (center : ‖F x-x‖ < R/8) :
    ball x (R/8) ⊆ F '' ball x R := by
  intro z hz
  let T := closedBall x (R/2)
  let d (y : Space) := F y-y
  let g (y : Space) := z-d y
  have inside {y : Space} (hy : y ∈ T) : y ∈ ball x R :=
    (show dist y x ≤ R/2 from hy).trans_lt (half_lt_self positive)
  have xmem : x ∈ T := by change dist x x ≤ R/2; simp; positivity
  have smallReal : (c:ℝ) < 1/2 := by exact_mod_cast small
  have bound (y : Space) (hy : y ∈ T) : dist (g y) x < R/2 := by
    have disp : ‖d y-d x‖ ≤ (c:ℝ)*dist y x :=
      lip.dist_le_mul y (inside hy) x (inside xmem)
    have normBound : ‖d y‖ ≤ (c:ℝ)*(R/2)+‖d x‖ := by
      calc
        ‖d y‖ = ‖(d y-d x)+d x‖ := by rw [sub_add_cancel]
        _ ≤ ‖d y-d x‖+‖d x‖ := norm_add_le _ _
        _ ≤ (c:ℝ)*dist y x+‖d x‖ := add_le_add_left disp _
        _ ≤ (c:ℝ)*(R/2)+‖d x‖ := add_le_add_left
          (mul_le_mul_of_nonneg_left (show dist y x ≤ R/2 from hy) c.coe_nonneg) _
    have metric : dist (g y) x ≤ dist z x+‖d y‖ := by
      rw [dist_eq_norm,show g y-x=(z-x)-d y by dsimp [g]; abel]
      exact norm_sub_le _ _
    have close : dist z x < R/8 := hz
    change ‖d x‖ < R/8 at center
    nlinarith
  have maps : MapsTo g T T := fun y hy => (bound y hy).le
  have contraction : ContractingWith c (maps.restrict g T T) := by
    refine ⟨small.trans (by apply NNReal.coe_lt_coe.mp; norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (g u.val) (g v.val) ≤ (c:ℝ)*dist u.val v.val
    have estimate := lip.dist_le_mul u.val (inside u.property) v.val (inside v.property)
    simpa [MapsTo.restrict,g,d,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev] using! estimate
  obtain ⟨y,hy,fixed,_,_⟩ := ContractingWith.exists_fixedPoint'
    (show IsComplete T from isClosed_closedBall.isComplete) maps contraction xmem (edist_ne_top _ _)
  have equation : F y=z := by
    have eq : z-(F y-y)=y := fixed
    symm
    calc
      z = (z-(F y-y))+(F y-y) := (sub_add_cancel ..).symm
      _ = y+(F y-y) := by rw [eq]
      _ = F y := by abel
  exact ⟨y,inside hy,equation⟩

theorem inverse_displacement_on_fixed_ball (F : Space ≃ₜ Space) {x : Space} {R : ℝ}
    {c : ℝ≥0} (positive : 0 < R) (small : c < 1/2)
    (lip : LipschitzOnWith c (fun y => F y-y) (ball x R))
    (center : ‖F x-x‖ < R/8) :
    LipschitzOnWith (c/(1-c)) (fun y => F.symm y-y) (ball x (R/8)) :=
  (inverse_displacement_lipschitz F (small.trans (by apply NNReal.coe_lt_coe.mp; norm_num)) lip).mono
    (small_displacement_image_contains_ball F positive small lip center)

theorem inverse_displacement_bound_on_fixed_ball (F : Space ≃ₜ Space)
    {x : Space} {R : ℝ} {c : ℝ≥0} (positive : 0 < R) (small : c < 1/2)
    (lip : LipschitzOnWith c (fun y => F y-y) (ball x R))
    (center : ‖F x-x‖ < R/8) {z : Space} (hz : z ∈ ball x (R/8)) :
    ‖F.symm z-z‖ ≤ (c:ℝ)*R+‖F x-x‖ := by
  obtain ⟨y,hy,equation⟩ := small_displacement_image_contains_ball F positive small lip center hz
  have xmem : x ∈ ball x R := by simpa using! positive
  have estimate := lip.dist_le_mul y hy x xmem
  rw [←equation,F.symm_apply_apply,norm_sub_rev]
  calc
    ‖F y-y‖ = ‖(F y-y-(F x-x))+(F x-x)‖ := by rw [sub_add_cancel]
    _ ≤ ‖F y-y-(F x-x)‖+‖F x-x‖ := norm_add_le _ _
    _ ≤ (c:ℝ)*dist y x+‖F x-x‖ := add_le_add_left estimate _
    _ ≤ (c:ℝ)*R+‖F x-x‖ := add_le_add_left
      (mul_le_mul_of_nonneg_left (show dist y x ≤ R from le_of_lt hy) c.coe_nonneg) _

end
end Trefoil
