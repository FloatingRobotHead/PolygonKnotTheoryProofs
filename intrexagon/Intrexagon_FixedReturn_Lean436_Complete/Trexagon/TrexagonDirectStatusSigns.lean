import TrexagonCompat
import Trefoil.Ambient

namespace Trefoil.DirectStatus
open Filter Set Metric
open scoped Topology
noncomputable section

private theorem normalized_pair {ρ k : ℝ} (ν A B : Fin 2 → ℝ)
    (magA : ∀ j, |A j| = ρ) (magB : ∀ j, |B j| = ρ)
    (signs : ∀ j, 0 < A j*(k*ν j) ∧ B j*(k*ν j) < 0)
    (T : (Fin 2 → ℝ) → Set Space)
    (join : ∀ u v : ℝ, |u| = ρ → |v| = ρ →
      u*(k*ν 0) < 0 → v*(k*ν 1) < 0 →
      AmbientIsotopic (T ![-u,-v]) (T ![u,v])) :
    AmbientIsotopic (T A) (T B) := by
  have opposite (j : Fin 2) : A j = -B j := by
    rcases abs_eq_abs.mp ((magA j).trans (magB j).symm) with eq|eq
    · exact False.elim ((not_lt_of_ge (signs j).1.le) (eq ▸ (signs j).2))
    · exact eq
  have vecA : A = ![-B 0,-B 1] := by
    funext j
    fin_cases j <;> exact opposite _
  have vecB : B = ![B 0,B 1] := by funext j; fin_cases j <;> rfl
  exact vecA ▸ vecB ▸ join (B 0) (B 1) (magB 0) (magB 1) (signs 0).2 (signs 1).2

theorem false_of_opposite_physical_samples {t speed ρ k : ℝ}
    (speedNZ : speed ≠ 0) (scaleNZ : k ≠ 0)
    (ν : Fin 2 → ℝ) (label : ℝ → Fin 2 → ℝ) (T : (Fin 2 → ℝ) → Set Space)
    (mag : ∀ s j, |label s j| = ρ)
    (orient : ∀ᶠ s in 𝓝[≠] t, ∀ j : Fin 2,
      (0 < label s j*ν j ↔ (s-t)*speed < 0) ∧ (label s j*ν j < 0 ↔ 0 < (s-t)*speed))
    (samples : ∀ η > (0:ℝ), ∃ l ∈ Ioo (t-η) t, ∃ r ∈ Ioo t (t+η),
      IsUnknot (T (label l)) ∧ ¬IsUnknot (T (label r)))
    (join : ∀ u v : ℝ, |u| = ρ → |v| = ρ →
      u*(k*ν 0) < 0 → v*(k*ν 1) < 0 →
      AmbientIsotopic (T ![-u,-v]) (T ![u,v])) : False := by
  obtain ⟨η,hη,near⟩ := Metric.mem_nhdsWithin_iff.mp orient
  obtain ⟨l,hl,r,hr,left,right⟩ := samples η hη
  have lo := @near l ⟨by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hl.2)]
    linarith [hl.1], hl.2.ne⟩
  have hi := @near r ⟨by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hr.1)]
    linarith [hr.2], hr.1.ne'⟩
  have signs {x y : ℝ} (positive : ∀ j, 0 < label x j*ν j)
      (negative : ∀ j, label y j*ν j < 0) : AmbientIsotopic (T (label x)) (T (label y)) := by
    rcases lt_or_gt_of_ne scaleNZ with kn|kp
    · apply AmbientIsotopic.symm
      apply normalized_pair ν (label y) (label x) (mag y) (mag x) _ T join
      intro j
      rw [mul_left_comm (label y j),mul_left_comm (label x j)]
      exact ⟨mul_pos_of_neg_of_neg kn (negative j),mul_neg_of_neg_of_pos kn (positive j)⟩
    · apply normalized_pair ν (label x) (label y) (mag x) (mag y) _ T join
      intro j
      rw [mul_left_comm (label x j),mul_left_comm (label y j)]
      exact ⟨mul_pos kp (positive j),mul_neg_of_pos_of_neg kp (negative j)⟩
  have same : AmbientIsotopic (T (label l)) (T (label r)) := by
    rcases lt_or_gt_of_ne speedNZ with vn|vp
    · exact (signs (fun j => (hi j).1.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hr.1) vn))
        (fun j => (lo j).2.mpr (mul_pos_of_neg_of_neg (sub_neg.mpr hl.2) vn))).symm
    · exact signs (fun j => (lo j).1.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hl.2) vp))
        (fun j => (hi j).2.mpr (mul_pos (sub_pos.mpr hr.1) vp))
  exact right (same.symm.trans left)

end
end Trefoil.DirectStatus
