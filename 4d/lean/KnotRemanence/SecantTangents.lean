module

public import KnotRemanence.AnalyticWronskian
public import KnotRemanence.TangentIncidenceDimension
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

def transverseNormal (e : Fin 3 → ℝ) (i c : Fin 3) : Fin 3 → ℝ :=
  Pi.single i (e c) - Pi.single c (e i)

theorem transverseNormal_value (e p : Fin 3 → ℝ) (i c : Fin 3) :
    normalValue (transverseNormal e i c) p = e c * p i - e i * p c := by
  fin_cases i <;> fin_cases c <;> simp [normalValue, transverseNormal] <;> ring

theorem transverseNormal_ne_zero (e : Fin 3 → ℝ) (i c : Fin 3)
    (hic : i ≠ c) (hc : e c ≠ 0) : transverseNormal e i c ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [transverseNormal, hic] at hi
  exact hc hi

theorem normalValue_linear_combination (N M p : Fin 3 → ℝ) (a b : ℝ) :
    normalValue (a • N - b • M) p = a * normalValue N p - b * normalValue M p := by
  simp only [normalValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem transverse_planeEquation (γ : ℝ → Fin 3 → ℝ) (A e : Fin 3 → ℝ)
    (i c : Fin 3) (t : ℝ) :
    planeEquation γ (transverseNormal e i c) (normalValue (transverseNormal e i c) A) t =
      e c * (γ t i - A i) - e i * (γ t c - A c) := by
  change normalValue (transverseNormal e i c) (γ t) -
    normalValue (transverseNormal e i c) A = _
  rw [transverseNormal_value, transverseNormal_value]
  ring

theorem transverse_wronskian_zero (z e v : Fin 3 → ℝ) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : scalarTriple z e v = 0) :
    (e c * v a - e a * v c) * (e c * z b - e b * z c) -
      (e c * z a - e a * z c) * (e c * v b - e b * v c) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num at *
  all_goals simp only [scalarTriple] at h
  all_goals first | linear_combination e 0 * h | linear_combination -(e 0) * h |
    linear_combination e 1 * h | linear_combination -(e 1) * h |
    linear_combination e 2 * h | linear_combination -(e 2) * h

/-- A nonplanar analytic curve cannot have every tangent in the plane spanned
by a fixed nonzero direction and the displacement from a fixed point. -/
theorem nonplanar_secant_tangent_witness (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) (A e : Fin 3 → ℝ) (he : e ≠ 0) :
    ∃ t, scalarTriple (γ t - A) e (sourceVelocity γ t) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨c, hc⟩ : ∃ c, e c ≠ 0 := by
    by_contra h
    push Not at h
    exact he (funext h)
  obtain ⟨b, hbc⟩ : ∃ b : Fin 3, b ≠ c := exists_ne c
  obtain ⟨a, hba, hac⟩ := fin_three_remaining_index b c hbc
  have hab : a ≠ b := Ne.symm hba
  let f : ℝ → ℝ := fun t => e c * (γ t a - A a) - e a * (γ t c - A c)
  let g : ℝ → ℝ := fun t => e c * (γ t b - A b) - e b * (γ t c - A c)
  have hf (t : ℝ) : AnalyticAt ℝ f t :=
    (analyticAt_const.mul ((hγ a t).sub analyticAt_const)).sub
      (analyticAt_const.mul ((hγ c t).sub analyticAt_const))
  have hg (t : ℝ) : AnalyticAt ℝ g t :=
    (analyticAt_const.mul ((hγ b t).sub analyticAt_const)).sub
      (analyticAt_const.mul ((hγ c t).sub analyticAt_const))
  have df (t : ℝ) : deriv f t = e c * sourceVelocity γ t a - e a * sourceVelocity γ t c :=
    ((((hγ a t).differentiableAt.hasDerivAt.sub_const (A a)).const_mul (e c)).sub
      (((hγ c t).differentiableAt.hasDerivAt.sub_const (A c)).const_mul (e a))).deriv
  have dg (t : ℝ) : deriv g t = e c * sourceVelocity γ t b - e b * sourceVelocity γ t c :=
    ((((hγ b t).differentiableAt.hasDerivAt.sub_const (A b)).const_mul (e c)).sub
      (((hγ c t).differentiableAt.hasDerivAt.sub_const (A c)).const_mul (e b))).deriv
  obtain ⟨x, hx⟩ := nonplanar_plane_witness γ hn (transverseNormal e b c)
    (transverseNormal_ne_zero e b c hbc hc) (normalValue (transverseNormal e b c) A)
  rw [transverse_planeEquation] at hx
  have hrel := analytic_wronskian_relation f g hf hg (fun t => by
    rw [df, dg]
    exact transverse_wronskian_zero (γ t - A) e (sourceVelocity γ t)
      a b c hab hac hbc (hall t)) x hx
  let N := g x • transverseNormal e a c - f x • transverseNormal e b c
  have hN : N ≠ 0 := by
    intro h
    have hval := congrFun h a
    have : g x * e c = 0 := by
      simpa [N, transverseNormal, Pi.smul_apply, hab, hac, Ne.symm hab, smul_eq_mul] using hval
    exact (mul_ne_zero hx hc) this
  obtain ⟨t, ht⟩ := nonplanar_plane_witness γ hn N hN (normalValue N A)
  apply ht
  change normalValue N (γ t) - normalValue N A = 0
  dsimp [N]
  rw [normalValue_linear_combination, normalValue_linear_combination]
  simp only [transverseNormal_value]
  have hr := hrel t
  dsimp [f, g] at hr
  linear_combination hr

end
end KnotRemanence
