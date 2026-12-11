import TrexagonCompat
import Trefoil.StationaryCubeAtLoss

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter Metric GraphMetric
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ}
variable (D : SourceBumps K a t n)

theorem chamber_switch_at_amplitude (j : Fin n) (b : Fin n → ℝ)
    {ρ R : ℝ} (ρpos : 0 < ρ) (inside : ρ < R)
    (spectators : ∀ k, k ≠ j → b k ≠ 0 ∧ |b k| < R)
    (box : ∀ z : Fin n → ℝ, (∀ k, |z k| < R) →
      D.family.regularEdges (t,z) ∧ ((∀ k, z k ≠ 0) → D.family.onlyJoins (t,z)))
    (small : ∀ᶠ d in 𝓝 (0:ℝ), d ≠ 0 →
      AmbientIsotopic (D.family.trace (t,Function.update b j d))
        (D.family.trace (t,Function.update b j (-d)))) :
    AmbientIsotopic (D.family.trace (t,Function.update b j ρ))
      (D.family.trace (t,Function.update b j (-ρ))) := by
  let T (d : ℝ) := D.family.trace (t,Function.update b j d)
  have cv : Continuous (fun d : ℝ => (t,Function.update b j d)) := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro k
    by_cases eq : k = j
    · subst k
      simpa only [Function.update_self] using! (continuous_id : Continuous (fun d : ℝ => d))
    · simpa only [Function.update_of_ne eq] using!
        (continuous_const : Continuous (fun _ : ℝ => b k))
  have loc (d : ℝ) (nz : d ≠ 0) (bound : |d| ≤ ρ) :
      ∀ᶠ s in 𝓝 d, AmbientIsotopic (T d) (T s) := by
    have bounds (k) : |Function.update b j d k| < R := by
      by_cases eq : k = j
      · subst k; simpa using! bound.trans_lt inside
      · simpa [Function.update_of_ne eq] using! (spectators k eq).2
    have nonzero (k) : Function.update b j d k ≠ 0 := by
      by_cases eq : k = j
      · subst k; simpa using! nz
      · simpa [Function.update_of_ne eq] using! (spectators k eq).1
    have reg := box _ bounds
    exact cv.continuousAt.eventually (D.family.local_motion reg.1 (reg.2 nonzero))
  obtain ⟨δ,δpos,use⟩ := Metric.mem_nhds_iff.mp small
  let e := min ρ δ / 2
  have ep : 0 < e := half_pos (lt_min ρpos δpos)
  have eb := half_lt_self (lt_min ρpos δpos)
  have er : e ≤ ρ := (eb.trans_le (min_le_left ..)).le
  have ed : e < δ := eb.trans_le (min_le_right ..)
  have switch : AmbientIsotopic (T e) (T (-e)) :=
    use (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ep] using! ed) ep.ne'
  have pos := family_motion_on_connected T (isPreconnected_Icc (a:=e) (b:=ρ))
    (fun s hs => loc s (ep.trans_le hs.1).ne' (by simpa [abs_of_pos (ep.trans_le hs.1)] using! hs.2))
    (right_mem_Icc.mpr er) (left_mem_Icc.mpr er)
  have neg := family_motion_on_connected T (isPreconnected_Icc (a:=-ρ) (b:=-e))
    (fun s hs => loc s (hs.2.trans_lt (neg_lt_zero.mpr ep)).ne (by
      rw [abs_of_neg (hs.2.trans_lt (neg_lt_zero.mpr ep))]; linarith [hs.1]))
    (right_mem_Icc.mpr (neg_le_neg er)) (left_mem_Icc.mpr (neg_le_neg er))
  exact pos.trans (switch.trans neg)

theorem linked_chamber_switches (D : SourceBumps K a t 2) {ρ R u v : ℝ}
    (ρpos : 0 < ρ) (inside : ρ < R) (hu : |u| = ρ) (hv : |v| = ρ)
    (box : ∀ z : Fin 2 → ℝ, (∀ k, |z k| < R) →
      D.family.regularEdges (t,z) ∧ ((∀ k, z k ≠ 0) → D.family.onlyJoins (t,z)))
    (first : ∀ᶠ d in 𝓝 (0:ℝ), d ≠ 0 →
      AmbientIsotopic (D.family.trace (t,![d,-v])) (D.family.trace (t,![-d,-v])))
    (second : ∀ᶠ d in 𝓝 (0:ℝ), d ≠ 0 →
      AmbientIsotopic (D.family.trace (t,![u,d])) (D.family.trace (t,![u,-d]))) :
    AmbientIsotopic (D.family.trace (t,![-u,-v])) (D.family.trace (t,![u,-v])) ∧
    AmbientIsotopic (D.family.trace (t,![u,-v])) (D.family.trace (t,![u,v])) ∧
    AmbientIsotopic (D.family.trace (t,![-u,-v])) (D.family.trace (t,![u,v])) := by
  have upd0 (d : ℝ) : Function.update (fun _ : Fin 2 => -v) 0 d = ![d,-v] := by
    funext k; fin_cases k <;> simp
  have upd1 (d : ℝ) : Function.update (fun _ : Fin 2 => u) 1 d = ![u,d] := by
    funext k; fin_cases k <;> simp
  have vz : v ≠ 0 := by intro hz; simp [hz] at hv; linarith
  have uz : u ≠ 0 := by intro hz; simp [hz] at hu; linarith
  have step0 := D.chamber_switch_at_amplitude 0 (fun _ => -v) ρpos inside
    (fun _ _ => ⟨neg_ne_zero.mpr vz,by simpa [abs_neg,hv] using! inside⟩) box
    (by simpa only [upd0] using! first)
  have step1 := D.chamber_switch_at_amplitude 1 (fun _ => u) ρpos inside
    (fun _ _ => ⟨uz,hu ▸ inside⟩) box (by simpa only [upd1] using! second)
  simp only [upd0] at step0
  simp only [upd1] at step1
  have orient0 : AmbientIsotopic (D.family.trace (t,![-u,-v])) (D.family.trace (t,![u,-v])) := by
    by_cases sign : 0 ≤ u
    · have eq : u = ρ := (abs_of_nonneg sign).symm.trans hu
      simpa [eq] using! step0.symm
    · have eq : -u = ρ := (abs_of_neg (lt_of_not_ge sign)).symm.trans hu
      simpa [eq,show u = -ρ by linarith] using! step0
  have orient1 : AmbientIsotopic (D.family.trace (t,![u,-v])) (D.family.trace (t,![u,v])) := by
    by_cases sign : 0 ≤ v
    · have eq : v = ρ := (abs_of_nonneg sign).symm.trans hv
      simpa [eq] using! step1.symm
    · have eq : -v = ρ := (abs_of_neg (lt_of_not_ge sign)).symm.trans hv
      simpa [eq,show v = -ρ by linarith] using! step1
  exact ⟨orient0,orient1,orient0.trans orient1⟩

end
end Trefoil.OneHole.Extraction.SourceBumps
