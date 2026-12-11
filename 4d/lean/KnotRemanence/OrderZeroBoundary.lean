module
public import KnotRemanence.AnalyticKnotRemanence
public import KnotRemanence.FiniteType
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- An explicit spatial analytic unknot, a height graph over the unit circle. -/
def boundaryCircle (z : Circle) : Point3 :=
  ![(z : ℂ).re, (z : ℂ).im, (z : ℂ).re ^ 2]

theorem boundaryCircle_embedding : IsEmbedding boundaryCircle := by
  have hc : Continuous boundaryCircle := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact (Complex.continuous_re.comp continuous_subtype_val).pow 2
  apply (hc.isClosedEmbedding _).isEmbedding
  intro z w h
  exact Subtype.ext (Complex.ext (congrFun h 0) (congrFun h 1))

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem boundaryCircle_parameter (t : ℝ) :
    angularLift (2*Real.pi) boundaryCircle t = ![Real.cos t,Real.sin t,(Real.cos t)^2] := by
  have h : 2*Real.pi ≠ 0 := by positivity
  unfold angularLift boundaryCircle
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_self h,one_mul]
  simp [Circle.coe_exp,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem boundaryCircle_analytic (i : Fin 3) (t : ℝ) :
    AnalyticAt ℝ (fun s => angularLift (2*Real.pi) boundaryCircle s i) t := by
  simp only [boundaryCircle_parameter]
  fin_cases i
  · exact Real.analyticAt_cos
  · exact Real.analyticAt_sin
  · exact Real.analyticAt_cos.pow 2

theorem boundaryCircle_regular (t : ℝ) :
    sourceVelocity (angularLift (2*Real.pi) boundaryCircle) t ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [sourceVelocity,boundaryCircle_parameter] at h₀ h₁
  change deriv Real.cos t = 0 at h₀
  change deriv Real.sin t = 0 at h₁
  rw [Real.deriv_cos] at h₀
  rw [Real.deriv_sin] at h₁
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem boundaryCircle_nonplanar : ¬ Coplanar ℝ (range boundaryCircle) := by
  let γ := angularLift (2*Real.pi) boundaryCircle
  have hw : HasSpatialWitness γ := by
    refine ⟨![0,Real.pi/2,Real.pi,-(Real.pi/2)],?_⟩
    change scalarTriple (γ (Real.pi/2) - γ 0) (γ Real.pi - γ 0) (γ (-(Real.pi/2)) - γ 0) ≠ 0
    norm_num [γ,boundaryCircle_parameter,scalarTriple,Real.cos_pi_div_two,Real.sin_pi_div_two]
  have hn := (hasSpatialWitness_iff_not_coplanar γ).mp hw
  have hsub : range γ ⊆ range boundaryCircle := by
    rintro _ ⟨s,rfl⟩
    exact ⟨_,rfl⟩
  exact fun hc => hn (Coplanar.subset hsub hc)

/-- The unrestricted statement in the original wording fails already for
the constant-one invariant, for every choice of geometric resolution system.
The curve meets the same analytic and spatial hypotheses as the main theorem. -/
theorem zero_order_counterexample {S : Type*} (R : ResolutionSystem (Set Point3) S 0) :
    ∃ (K : Circle → Point3) (v : Set Point3 → ℤ),
      IsEmbedding K ∧ (∀ i t, AnalyticAt ℝ (fun s => angularLift (2*Real.pi) K s i) t) ∧
      (∀ t, sourceVelocity (angularLift (2*Real.pi) K) t ≠ 0) ∧
      ¬ Coplanar ℝ (range K) ∧ TraceIsotopyInvariant v ∧ HasOrder R v ∧ v (range K) ≠ 0 ∧
      ¬ (∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*0 ∧
        u ∈ orderedParameterChamber n 0 (2*Real.pi) ∧
        v (numberedPolygon hn (fun i => angularLift (2*Real.pi) K (u i))).trace ≠ 0) := by
  refine ⟨boundaryCircle,fun _ => 1,boundaryCircle_embedding,boundaryCircle_analytic,
    boundaryCircle_regular,boundaryCircle_nonplanar,?_,?_,by norm_num,?_⟩
  · intro _ _ _
    rfl
  · intro _
    exact altSum_constant_succ 0 (1 : ℤ)
  · rintro ⟨n,hn,u,hle,_⟩
    omega

end
end KnotRemanence
