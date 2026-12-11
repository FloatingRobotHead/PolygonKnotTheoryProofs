import IntrinsicEndpoint
import LocalizationChecks
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace KnotRemanence.Oriented.SpatialOrderAudit
open Set Filter Topology
open scoped ContDiff
noncomputable section

def resolveLift {m : ℕ} (K : ℝ → Point3) (q : Fin m × Bool → ℝ)
    (N : Fin m → Point3) (b : Cube m) (δ ε t : ℝ) : Point3 :=
  fun k => K t k + ∑ i, ((if b i then ε else -ε) * bump (q (i,false)) δ t) * N i k

theorem resolveLift_periodic {m : ℕ} (K : ℝ → Point3) (q : Fin m × Bool → ℝ)
    (N : Fin m → Point3) (b : Cube m) (δ ε : ℝ) (per : Function.Periodic K 1) :
    Function.Periodic (resolveLift K q N b δ ε) 1 := by
  intro t
  ext k
  simp only [resolveLift,per t,bump,gap]
  apply congrArg (K t k + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [show (t+1-q (i,false))*(2*Real.pi)=(t-q (i,false))*(2*Real.pi)+2*Real.pi by ring,
    Real.cos_add_two_pi]

theorem resolveLift_smooth {m : ℕ} (K : ℝ → Point3) (q : Fin m × Bool → ℝ)
    (N : Fin m → Point3) (b : Cube m) (δ ε : ℝ) (sm : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (resolveLift K q N b δ ε) := by
  apply contDiff_pi.mpr
  intro k
  apply (contDiff_pi.mp sm k).add
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul (bump_smooth _ _)).mul contDiff_const

private theorem velocity_fract {K : ℝ → Point3} (per : Function.Periodic K 1) (t : ℝ) :
    sourceVelocity K t = sourceVelocity K (Int.fract t) := by
  ext k
  let f := fun s => K s k
  have per' (m : ℤ) : (fun s : ℝ => f (s + (m:ℝ))) = f := by
    funext s
    exact congrFun (by simpa using per.int_mul m s : K (s+(m:ℝ)) = K s) k
  have e : t+((-⌊t⌋:ℤ):ℝ) = Int.fract t := by unfold Int.fract; push_cast; ring
  change deriv f t=deriv f (Int.fract t)
  rw [←e,←deriv_comp_add_const f,_root_.congrArg deriv (per' _) ]

private theorem smooth_velocity {K : ℝ → Point3} (s : ContDiff ℝ ∞ K) :
    Continuous (sourceVelocity K) :=
  continuous_pi fun k => (contDiff_pi.mp s k).continuous_deriv (by simp)

/-- For fixed support the resolved curves are all regular for sufficiently
small displacements. The bound is uniform in time and the finitely many signs. -/
theorem resolve_regular_eventually {m : ℕ} (K : ℝ → Point3) (q : Fin m × Bool → ℝ)
    (N : Fin m → Point3) (per : Function.Periodic K 1) (sm : ContDiff ℝ ∞ K)
    (reg : ∀ t, sourceVelocity K t ≠ 0) (δ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b : Cube m, ∀ t, sourceVelocity (resolveLift K q N b δ ε) t ≠ 0 := by
  classical
  apply eventually_all.mpr
  intro b
  let P := resolveLift (fun _ => 0) q N b δ 1
  have ps : ContDiff ℝ ∞ P := resolveLift_smooth _ _ _ _ _ _ contDiff_const
  have heq (ε) : resolveLift K q N b δ ε = fun t => K t + ε • P t := by
    funext t k
    change _ = K t k + ε * P t k
    simp only [P,resolveLift,Pi.zero_apply,zero_add,Finset.mul_sum]
    apply congrArg (K t k + ·)
    apply Finset.sum_congr rfl
    intro i _
    cases h : b i <;> simp [h] <;> ring
  have vel (ε t) : sourceVelocity (resolveLift K q N b δ ε) t =
      sourceVelocity K t + ε • sourceVelocity P t := by
    rw [heq]
    ext k
    have k1 := ((contDiff_pi.mp sm k).differentiable (by simp)).differentiableAt (x:=t)
    have k2 := ((contDiff_pi.mp ps k).differentiable (by simp)).differentiableAt (x:=t)
    exact (k1.hasDerivAt.add (k2.hasDerivAt.const_mul ε)).deriv
  let I := Icc (0:ℝ) 1
  have ne : I.Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn ne (smooth_velocity sm).norm.continuousOn
  obtain ⟨c,hc,hmax⟩ := isCompact_Icc.exists_isMaxOn ne (smooth_velocity ps).norm.continuousOn
  have minpos := norm_pos_iff.mpr (reg a)
  have denom : 0<‖sourceVelocity P c‖+1 := by positivity
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < ‖sourceVelocity K a‖/(‖sourceVelocity P c‖+1) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (div_pos minpos denom))
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε := self_mem_nhdsWithin
  filter_upwards [ev,pos] with ε small hp
  intro t
  rw [velocity_fract (resolveLift_periodic _ _ _ _ _ _ per), vel]
  let u:=Int.fract t
  have hu : u ∈ I := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have low := hmin hu
  have high := hmax hu
  have short : ‖ε • sourceVelocity P u‖ < ‖sourceVelocity K u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left (lt_of_le_of_lt high (by linarith)) hp).trans
      ((lt_div_iff₀ denom).mp small)) low
  intro z
  have eq : sourceVelocity K u = -(ε • sourceVelocity P u) := eq_neg_of_add_eq_zero_left z
  exact (ne_of_lt short) (by rw [eq,norm_neg])
#print axioms resolve_regular_eventually
end
end KnotRemanence.Oriented.SpatialOrderAudit
