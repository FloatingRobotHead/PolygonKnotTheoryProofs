import TameCore

namespace KnotRemanence.Oriented.ClassicalTame
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- Uniform sampling gives a polygonal representative of every regular, embedded
period-one space curve with continuous velocity. The approximating isotopy
uses the original parametrization and preserves its orientation. -/
theorem tame_of_continuous_velocity {γ vel : ℝ → Point3}
    (per : Function.Periodic γ 1) (inj : InjOn γ (Ico 0 1))
    (speed : ∀ t, HasDerivAt γ (vel t) t) (cont : Continuous vel)
    (reg : ∀ t, vel t ≠ 0) : IsTame (closedSource 1 0 γ) := by
  obtain ⟨n,h,ε,hn,_,hε,mesh,close⟩ :=
    fine_grid_ambient_approximation 1 γ vel per inj speed cont reg
  let : NeZero n := ⟨by omega⟩
  let p (i : Fin n) := γ ((i.val:ℝ)*h)
  have fit (k : ℕ) (hk : k ≤ n) : ‖cyclicSamples p k - γ ((k:ℝ)*h)‖ ≤ ε := by
    rcases lt_or_eq_of_le hk with lt | rfl
    · let i : Fin n := ⟨k,lt⟩
      change ‖cyclicSamples p i.val - p i‖ ≤ ε
      simpa [cyclicSamples_value] using hε.le
    · rw [cyclicSamples_period_end,mesh]
      have eq : γ 1 = γ 0 := by simpa using per 0
      simpa [cyclicSamples,p,eq] using hε.le
  have art := close (cyclicSamples p) (cyclicSamples_period_end p) fit
  have hn' : 3 ≤ n := by omega
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have eq : 1/(n:ℝ) = h := (div_eq_iff pos.ne').mpr (by linarith [mul_comm h (n:ℝ)])
  have related : AmbientRelated (closedSource 1 0 γ) (polygon hn' p) := by
    simpa only [polygon,eq] using art
  have cin : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (speed t).continuousAt)
  have source : IsEmbedding (closedSource 1 0 γ) :=
    (closedSource_isClosedEmbedding 1 0 γ cin.continuousOn (by simpa using (per 0).symm)
      (by simpa using inj)).isEmbedding
  exact ⟨n,hn',p,ambientRelated_isEmbedding related source,same_of_ambient related⟩

theorem regular_curve_tame {γ : ℝ → Point3}
    (per : Function.Periodic γ 1) (inj : InjOn γ (Ico 0 1))
    (sm : ContDiff ℝ 1 γ) (reg : ∀ t, sourceVelocity γ t ≠ 0) :
    IsTame (closedSource 1 0 γ) := by
  apply tame_of_continuous_velocity per inj (vel := sourceVelocity γ) _ _ reg
  · exact fun t => hasDerivAt_pi.mpr (fun i =>
      ((contDiff_pi.mp sm i).differentiable (by decide) t).hasDerivAt)
  · exact continuous_pi (fun i => (contDiff_pi.mp sm i).continuous_deriv_one)

theorem analytic_curve_tame {γ : ℝ → Point3}
    (per : Function.Periodic γ 1) (inj : InjOn γ (Ico 0 1))
    (analytic : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (reg : ∀ t, sourceVelocity γ t ≠ 0) : IsTame (closedSource 1 0 γ) := by
  apply regular_curve_tame per inj _ reg
  exact contDiff_pi.mpr (fun i => contDiff_iff_contDiffAt.mpr (fun t => (analytic i t).contDiffAt))

/-- The standard once-traversed planar circle defines a tame oriented knot. -/
theorem unknot_tame : IsTame unknot := by
  change IsTame (closedSource 1 0 Flat.round)
  apply regular_curve_tame Flat.round_periodic Flat.round_inj
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ 1 (fun t : ℝ => Real.cos (2*Real.pi*t))
      fun_prop
    · change ContDiff ℝ 1 (fun t : ℝ => Real.sin (2*Real.pi*t))
      fun_prop
    · exact contDiff_const
  · intro t zero
    have phase : HasDerivAt (fun t : ℝ => 2*Real.pi*t) (2*Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2*Real.pi)
    have hx := (Real.hasDerivAt_cos _).comp t phase
    have hy := (Real.hasDerivAt_sin _).comp t phase
    have x := congrFun zero 0
    have y := congrFun zero 1
    change deriv (Real.cos ∘ (fun t : ℝ => 2*Real.pi*t)) t = 0 at x
    change deriv (Real.sin ∘ (fun t : ℝ => 2*Real.pi*t)) t = 0 at y
    rw [hx.deriv] at x
    rw [hy.deriv] at y
    have nz : 2*Real.pi ≠ 0 := by positivity
    have s := neg_eq_zero.mp ((mul_eq_zero.mp x).resolve_right nz)
    have c := (mul_eq_zero.mp y).resolve_right nz
    simpa [s,c] using Real.sin_sq_add_cos_sq (2*Real.pi*t)

#print axioms unknot_tame
#print axioms regular_curve_tame
#print axioms analytic_curve_tame
end
end KnotRemanence.Oriented.ClassicalTame
