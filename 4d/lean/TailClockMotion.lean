import ExactCutTime
import SmoothPolygonIntegration
import SmoothPolygonEndpoint
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section

def smoothToExact {R : ℝ} (hR : 6 ≤ R) : ℝ ≃o ℝ :=
  (strictMono_of_deriv_pos (exactTime_speed hR)).orderIsoOfSurjective _ (by
    intro y
    let l := min y (-(R+1))
    let u := max y (R+1)
    have hl : exactTime R l = l := exactTime_tail hR (le_abs.mpr (Or.inr (by dsimp [l]; linarith [min_le_right y (-(R+1))])))
    have hu : exactTime R u = u := exactTime_tail hR (le_abs.mpr (Or.inl (le_max_right ..)))
    have a : l ≤ y := min_le_left ..; have b : y ≤ u := le_max_left ..
    obtain ⟨z,_,e⟩ := intermediate_value_Icc (a.trans b) (exactTime_smooth R).continuous.continuousOn
      (show y ∈ Icc (exactTime R l) (exactTime R u) by rw [hl,hu]; exact ⟨a,b⟩)
    exact ⟨z,e⟩)

theorem inverseTime_smooth {R : ℝ} (hR : 6 ≤ R) : ContDiff ℝ ∞ (smoothToExact hR).symm := by
  let q := (smoothToExact hR).toHomeomorph
  exact q.contDiff_symm_deriv (fun x => (exactTime_speed hR x).ne')
    (fun x => ((exactTime_smooth R).differentiable (by simp) x).hasDerivAt) (exactTime_smooth R)

theorem inverseTime_speed {R : ℝ} (hR : 6 ≤ R) (t : ℝ) : 0 < deriv (smoothToExact hR).symm t := by
  let q := (smoothToExact hR).toHomeomorph
  have pos := exactTime_speed hR (q.symm t)
  have hd := q.toOpenPartialHomeomorph.hasDerivAt_symm (a := t) (mem_univ _) pos.ne'
    (((exactTime_smooth R).differentiable (by simp) (q.symm t)).hasDerivAt)
  change 0 < deriv q.toOpenPartialHomeomorph.symm t
  rw [hd.deriv]; exact inv_pos.mpr pos

def smoothToOld {R : ℝ} (hR : 6 ≤ R) : ℝ ≃o ℝ :=
  (toOld_strict (show 2 < R by linarith)).orderIsoOfSurjective _ (toOld_bijective _).surjective

theorem smoothToOld_tail {R s : ℝ} (hR : 6 ≤ R) (h : R ≤ |s|) : smoothToOld hR s = s := by
  have r : 2 < R := by linarith
  apply (longCutClock_strictMono r).injective
  rw [show longCutClock R (smoothToOld hR s) = smoothClock s from clock_toOld r s]
  rcases le_abs.mp h with b|b
  · rw [smoothClock_right (by linarith),longCutClock_right r b]
  · rw [smoothClock_left (by linarith),longCutClock_left r (by linarith)]

theorem twoTimes_core {R s : ℝ} (hR : 6 ≤ R) (h : |s| ≤ R) : smoothToOld hR s = smoothToExact hR s := by
  have m := (smoothToOld hR).monotone
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have ll := m lo; have uu := m hi
  have pos : 0 ≤ R := by linarith
  rw [smoothToOld_tail (s:=R) hR (by simp [abs_of_nonneg pos])] at uu
  rw [smoothToOld_tail (s := -R) hR (by simp [abs_of_nonneg pos])] at ll
  have e : longCutClock R (smoothToOld hR s) = smoothClock s := clock_toOld (show 2 < R by linarith) s
  rw [longCutClock_middle ll uu] at e
  change _ = exactTime R s
  rw [exactTime_core h,affineTime]
  apply (eq_div_iff (longCutSlope_pos (show 2<R by linarith)).ne').mpr
  linarith [mul_comm (smoothToOld hR s) (longCutSlope R)]

/-- Applying a line homeomorphism to one coordinate. -/
private def firstCoord (f : ℝ ≃ₜ ℝ) : PullSpace ≃ₜ PullSpace where
  toFun p := pullPoint (f (p 0)) (p 1) (p 2)
  invFun p := pullPoint (f.symm (p 0)) (p 1) (p 2)
  left_inv p := by change pullPoint (f.symm (f _)) _ _ = _; rw [f.symm_apply_apply]; exact pullPoint_of_pullProjection p
  right_inv p := by change pullPoint (f (f.symm _)) _ _ = _; rw [f.apply_symm_apply]; exact pullPoint_of_pullProjection p
  continuous_toFun := by apply continuous_pi; intro i; fin_cases i
                         · exact f.continuous.comp (continuous_apply 0)
                         · exact continuous_apply 1
                         · exact continuous_apply 2
  continuous_invFun := by apply continuous_pi; intro i; fin_cases i
                          · exact f.symm.continuous.comp (continuous_apply 0)
                          · exact continuous_apply 1
                          · exact continuous_apply 2

/-- A coordinate rotation followed by its inverse after conjugation realizes
opposite coordinate changes through an ambient isotopy starting at the identity. -/
def tailMotion (f : ℝ ≃ₜ ℝ) : AmbientIsotopy PullSpace :=
  (coordinateCycle.conjugate (firstCoord f)).trans (coordinateCycle.trans coordinateCycle)

theorem tailMotion_end (f : ℝ ≃ₜ ℝ) (p : PullSpace) :
    (tailMotion f).homeomorph 1 p = pullPoint (f (p 0)) (p 1) (f.symm (p 2)) := by
  change coordinateCycle.homeomorph 1 (coordinateCycle.homeomorph 1
    ((firstCoord f).symm (coordinateCycle.homeomorph 1 ((firstCoord f) p)))) = _
  simp only [coordinateCycle_endpoint]; rfl

end
end KnotRemanence.PolygonRounding
