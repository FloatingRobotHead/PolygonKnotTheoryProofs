import TrexagonCompat
import SingleContactPrivateSides

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem scaled_first {U V : Space} (ind : LinearIndependent ℝ ![U,V])
    {q : ℝ} (nz : q≠0) : LinearIndependent ℝ ![q • U,V] := by
  have h := (LinearIndependent.pair_add_smul_add_smul_iff
    (x:=U) (y:=V) q (0:ℝ) (0:ℝ) (1:ℝ)).mpr ⟨ind,by simpa using! nz⟩
  simpa using! h

theorem exposed_source_secant_independent {K : AnalyticKnot} {a s : ℝ}
    (exposed : Exposed K a) (different : K.curve s≠K.curve a) :
    LinearIndependent ℝ ![K.curve s-K.curve a,deriv K.curve a] := by
  apply linearIndependent_fin2.mpr
  refine ⟨K.regular a,?_⟩
  intro q eq
  change q • deriv K.curve a=K.curve s-K.curve a at eq
  apply PhysicalWall.exposed_no_tangent_secant exposed different q
  rw [eq]
  abel

theorem localized_private_graph_tangents (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      LinearIndependent ℝ ![K.curve (E.D.cut i).1-K.curve E.a,deriv K.curve E.a] ∧
      LinearIndependent ℝ ![K.curve E.b-K.curve E.a,deriv K.curve E.a] ∧
      LinearIndependent ℝ ![K.curve E.a-K.curve (E.D.cut i).1,deriv K.curve (E.D.cut i).1] ∧
      LinearIndependent ℝ ![K.curve E.b-K.curve (E.D.cut i).2,deriv K.curve (E.D.cut i).2] ∧
      LinearIndependent ℝ ![K.curve (E.D.cut i).2-K.curve E.b,deriv K.curve E.b] ∧
      LinearIndependent ℝ ![K.curve E.a-K.curve E.b,deriv K.curve E.b] := by
  obtain ⟨x,hx,hit⟩ := site.2
  let U := K.curve t-K.curve a
  have firstDir : K.curve a-K.curve i=(-x) • U := by rw [hit];unfold edge U;module
  have lastDir : K.curve t-K.curve i=(1-x) • U := by rw [hit];unfold edge U;module
  have reverseDir : K.curve i-K.curve t=(x-1) • U := by rw [hit];unfold edge U;module
  have outerDir : K.curve a-K.curve t=(-1:ℝ) • U := by dsimp [U];module
  let V₁ (z : ℝ × ℝ) : Fin 2 → Space := ![K.curve a-K.curve z.1,deriv K.curve z.1]
  let V₂ (z : ℝ × ℝ) : Fin 2 → Space := ![K.curve z.2-K.curve z.1,deriv K.curve z.1]
  let V₃ (z : ℝ × ℝ) : Fin 2 → Space := ![K.curve z.1-K.curve z.2,deriv K.curve z.2]
  let V₄ (z : ℝ × ℝ) : Fin 2 → Space := ![K.curve a-K.curve z.2,deriv K.curve z.2]
  have kcont := (K.analytic.contDiff (n:=1)).continuous
  have dcont : Continuous (deriv K.curve) := (K.analytic.contDiff (n:=1)).continuous_deriv (by norm_num)
  have c₁ : Continuous V₁ := by apply continuous_pi;intro j;fin_cases j <;> dsimp [V₁] <;> fun_prop
  have c₂ : Continuous V₂ := by apply continuous_pi;intro j;fin_cases j <;> dsimp [V₂] <;> fun_prop
  have c₃ : Continuous V₃ := by apply continuous_pi;intro j;fin_cases j <;> dsimp [V₃] <;> fun_prop
  have c₄ : Continuous V₄ := by apply continuous_pi;intro j;fin_cases j <;> dsimp [V₄] <;> fun_prop
  have h₁ : LinearIndependent ℝ (V₁ (i,t)) := by
    dsimp [V₁];rw [firstDir];exact scaled_first active (neg_ne_zero.mpr hx.1.ne')
  have h₂ : LinearIndependent ℝ (V₂ (i,t)) := by
    dsimp [V₂];rw [lastDir];exact scaled_first active (sub_ne_zero.mpr hx.2.ne')
  have h₃ : LinearIndependent ℝ (V₃ (i,t)) := by
    dsimp [V₃];rw [reverseDir];exact scaled_first moving (sub_ne_zero.mpr hx.2.ne)
  have h₄ : LinearIndependent ℝ (V₄ (i,t)) := by
    dsimp [V₄];rw [outerDir];exact scaled_first moving (by norm_num)
  have near₁ : ∀ᶠ z in 𝓝 (i,t), LinearIndependent ℝ (V₁ z) := c₁.continuousAt h₁.eventually
  have near₂ : ∀ᶠ z in 𝓝 (i,t), LinearIndependent ℝ (V₂ z) := c₂.continuousAt h₂.eventually
  have near₃ : ∀ᶠ z in 𝓝 (i,t), LinearIndependent ℝ (V₃ z) := c₃.continuousAt h₃.eventually
  have near₄ : ∀ᶠ z in 𝓝 (i,t), LinearIndependent ℝ (V₄ z) := c₄.continuousAt h₄.eventually
  have valid := near₁.and (near₂.and (near₃.and near₄))
  obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp valid
  obtain ⟨η,ep,cutNear⟩ := localized_cut_parameters_near K span dp
  refine ⟨min d η,lt_min dp ep,?_⟩
  intro E loc
  have anchor := loc.anchor
  subst a
  have order := E.D.order i loc.active.1
  have pair := (order.2.1.trans order.2.2.1).le
  have small : ∀ y∈Icc (E.D.cut i).1 (E.D.cut i).2,dist y i<d :=
    cutNear E.D loc.bracket.2.1.le
      (fun j => (loc.support j).trans (ball_subset_ball (min_le_right ..))) i loc.active.1
  have bt : dist E.b t<d := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2,
      E.times.2.1,E.times.2.2.1,E.times.2.2.2.1,E.times.2.2.2.2.1,min_le_left d η]
  have nearL := near (show ((E.D.cut i).1,E.b)∈ball (i,t) d from
    max_lt (small _ ⟨le_rfl,pair⟩) bt)
  have nearR := near (show ((E.D.cut i).2,E.b)∈ball (i,t) d from
    max_lt (small _ ⟨pair,le_rfl⟩) bt)
  have short : E.b<E.a+1 := E.times.2.2.2.1.trans
    (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  have earlier : (E.D.cut i).1<E.b :=
    (order.2.1.trans order.2.2.1).trans (order.2.2.2.trans (E.times.2.1.trans E.times.2.2.1))
  refine ⟨exposed_source_secant_independent exposed
    (curve_distinct_short K order.1 (earlier.trans short)),
    exposed_source_secant_independent exposed
      (curve_distinct_short K (order.1.trans earlier) short),
    nearL.1,nearR.2.1,nearR.2.2.1,nearR.2.2.2⟩

end
end Trefoil.OneHole.Extraction
