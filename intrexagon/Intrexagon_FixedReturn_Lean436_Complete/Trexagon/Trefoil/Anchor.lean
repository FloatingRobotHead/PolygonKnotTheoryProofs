import TrexagonCompat
import Trefoil.Statement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.Field.Periodic

namespace Trefoil
open Set Metric Filter
open scoped RealInnerProductSpace Topology

private theorem dense_normal_complement (q v : Space) (hv : v ≠ 0) :
    Dense {c : Space | ⟪q-c, v⟫ ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases h : ⟪q-x, v⟫ = 0
  · let t := r / (2*‖v‖)
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have ht : 0 < t := div_pos hr (by positivity)
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      calc
        _ = r/2 := by field_simp [hn.ne'] <;> ring
        _ < r := by linarith
    · change ⟪q - (x + t • v), v⟫ ≠ 0
      rw [← sub_sub, inner_sub_left, h, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact ne_of_lt (by nlinarith [mul_pos ht (sq_pos_of_pos hn)])
  · exact ⟨x, mem_ball_self hr, h⟩

theorem exposed_anchor_of_center (K : AnalyticKnot) (bad : Set ℝ) (c : Space)
    (avoid : ∀ t∈bad, ⟪K.curve t-c,deriv K.curve t⟫≠0) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ bad ∧ ∃ normal : Space,
      ⟪normal, deriv K.curve a⟫ = 0 ∧
      ∀ t, K.curve t ≠ K.curve a → ⟪normal, K.curve t⟫ < ⟪normal, K.curve a⟫ := by
  let F (t : ℝ) := ‖K.curve t - c‖ ^ 2
  have hdiff (x : ℝ) := differentiableAt_of_deriv_ne_zero (K.regular x)
  have hcont : Continuous K.curve := (show Differentiable ℝ K.curve from hdiff).continuous
  obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    (show ContinuousOn F (Icc 0 1) from (((hcont.sub continuous_const).norm).pow 2).continuousOn)
  obtain ⟨a, ha, hwa⟩ := K.periodic.exists_mem_Ico₀ zero_lt_one w
  have global (x : ℝ) : F x ≤ F a := by
    obtain ⟨y, hy, hxy⟩ := K.periodic.exists_mem_Ico₀ zero_lt_one x
    have h := hmax (Ico_subset_Icc_self hy)
    change ‖K.curve y - c‖ ^ 2 ≤ ‖K.curve w - c‖ ^ 2 at h
    simpa only [F, hxy, hwa] using! h
  have localMax : IsLocalMax F a := Filter.Eventually.of_forall global
  have hzero := localMax.deriv_eq_zero
  have hd := ((hdiff a).hasDerivAt.sub_const c).norm_sq.deriv
  change deriv F a = 2 * ⟪K.curve a - c, deriv K.curve a⟫ at hd
  have orth : ⟪K.curve a - c, deriv K.curve a⟫ = 0 := by linarith
  refine ⟨a, ha, fun h => avoid a h orth, K.curve a - c, orth, ?_⟩
  intro t hne
  have hp : 0 < ‖K.curve a - K.curve t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hg := global t
  change ‖K.curve t - c‖ ^ 2 ≤ ‖K.curve a - c‖ ^ 2 at hg
  rw [norm_sub_sq_real, norm_sub_sq_real] at hg
  rw [norm_sub_sq_real] at hp
  rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (K.curve t) c, real_inner_comm (K.curve a) c]
  linarith

theorem exposed_anchor (K : AnalyticKnot) (bad : Set ℝ) (countable : bad.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ bad ∧ ∃ normal : Space,
      ⟪normal, deriv K.curve a⟫ = 0 ∧
      ∀ t, K.curve t ≠ K.curve a → ⟪normal, K.curve t⟫ < ⟪normal, K.curve a⟫ := by
  letI : Countable bad := countable.to_subtype
  let ok (t : bad) : Set Space := {c | ⟪K.curve t - c, deriv K.curve t⟫ ≠ 0}
  have ho (t : bad) : IsOpen (ok t) :=
    isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨c, hc⟩ := (dense_iInter_of_isOpen ho
    (fun t => dense_normal_complement _ _ (K.regular t))).nonempty
  have avoid (t : bad) : ⟪K.curve t - c, deriv K.curve t⟫ ≠ 0 := (mem_iInter.mp hc t)
  exact exposed_anchor_of_center K bad c (fun t ht => avoid ⟨t,ht⟩)

end Trefoil
