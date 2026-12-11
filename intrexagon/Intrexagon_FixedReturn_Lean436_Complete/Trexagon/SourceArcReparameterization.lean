import TrexagonCompat
import EventPrivateCuts
import Mathlib.Analysis.Calculus.MeanValue

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

noncomputable def sourceArcAt (K : AnalyticKnot) (p : ℝ × ℝ) (u : ℝ) : Space :=
  K.curve ((1-u)*p.1+u*p.2)

noncomputable def sourceArcDisplacement (K : AnalyticKnot) (p₀ p : ℝ × ℝ) (u : ℝ) : Space :=
  sourceArcAt K p u-sourceArcAt K p₀ u

noncomputable def sourceArcDisplacementDerivative (K : AnalyticKnot) (p₀ p : ℝ × ℝ) (u : ℝ) : Space :=
  (p.2-p.1) • deriv K.curve ((1-u)*p.1+u*p.2)-
    (p₀.2-p₀.1) • deriv K.curve ((1-u)*p₀.1+u*p₀.2)

theorem sourceArcAt_hasDerivAt (K : AnalyticKnot) (p : ℝ × ℝ) (u : ℝ) :
    HasDerivAt (sourceArcAt K p)
      ((p.2-p.1) • deriv K.curve ((1-u)*p.1+u*p.2)) u := by
  have affine : HasDerivAt (fun s : ℝ => (1-s)*p.1+s*p.2) (p.2-p.1) u := by
    convert! (((hasDerivAt_id u).neg.const_add 1).mul_const p.1).add
      ((hasDerivAt_id u).mul_const p.2) using 1 <;> ring
  exact ((K.analytic _ trivial).differentiableAt.hasDerivAt).scomp u affine

theorem sourceArcDisplacement_hasDerivAt (K : AnalyticKnot) (p₀ p : ℝ × ℝ) (u : ℝ) :
    HasDerivAt (sourceArcDisplacement K p₀ p)
      (sourceArcDisplacementDerivative K p₀ p u) u :=
  (sourceArcAt_hasDerivAt K p u).sub (sourceArcAt_hasDerivAt K p₀ u)

theorem sourceArcDisplacement_small (K : AnalyticKnot) (p₀ : ℝ × ℝ)
    (ε : ℝ≥0) (positive : 0<ε) :
    ∀ᶠ p in 𝓝 p₀,
      LipschitzOnWith ε (sourceArcDisplacement K p₀ p) (Icc (0:ℝ) 1) ∧
      ∀ u∈Icc (0:ℝ) 1, ‖sourceArcDisplacement K p₀ p u‖<(ε:ℝ) := by
  have kcont := (K.analytic.contDiff (n:=1)).continuous
  have dcont : Continuous (deriv K.curve) :=
    (K.analytic.contDiff (n:=1)).continuous_deriv (by norm_num)
  have continuousDisplacement :
      Continuous (fun z : (ℝ × ℝ) × ℝ => sourceArcDisplacement K p₀ z.1 z.2) := by
    dsimp [sourceArcDisplacement,sourceArcAt]
    fun_prop
  have continuousDerivative :
      Continuous (fun z : (ℝ × ℝ) × ℝ => sourceArcDisplacementDerivative K p₀ z.1 z.2) := by
    dsimp [sourceArcDisplacementDerivative]
    fun_prop
  have derivatives : ∀ᶠ p in 𝓝 p₀,
      ∀ u∈Icc (0:ℝ) 1, ‖sourceArcDisplacementDerivative K p₀ p u‖<(ε:ℝ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    apply continuousDerivative.norm.continuousAt.eventually_lt_const
    simpa only [sourceArcDisplacementDerivative,sub_self,norm_zero] using!
      (show (0:ℝ)<ε from positive)
  have displacements : ∀ᶠ p in 𝓝 p₀,
      ∀ u∈Icc (0:ℝ) 1, ‖sourceArcDisplacement K p₀ p u‖<(ε:ℝ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    apply continuousDisplacement.norm.continuousAt.eventually_lt_const
    simpa only [sourceArcDisplacement,sub_self,norm_zero] using!
      (show (0:ℝ)<ε from positive)
  filter_upwards [derivatives,displacements] with p derivative displacement
  refine ⟨?_,displacement⟩
  apply (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun u hu => (sourceArcDisplacement_hasDerivAt K p₀ p u).hasDerivWithinAt)
  intro u hu
  exact_mod_cast (derivative u hu).le

@[simp] theorem sourceArcDisplacement_zero (K : AnalyticKnot) (p₀ p : ℝ × ℝ) :
    sourceArcDisplacement K p₀ p 0=K.curve p.1-K.curve p₀.1 := by
  simp [sourceArcDisplacement,sourceArcAt]

@[simp] theorem sourceArcDisplacement_one (K : AnalyticKnot) (p₀ p : ℝ × ℝ) :
    sourceArcDisplacement K p₀ p 1=K.curve p.2-K.curve p₀.2 := by
  simp [sourceArcDisplacement,sourceArcAt]

end
end Trefoil.OneHole.Extraction
