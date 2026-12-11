import IntrexagonSecantCharts436
import Trefoil.GenericContacts

/-!
# Return centers with countably many obstructed secant endpoints

The change-of-return step only needs nearby endpoints whose secant line has no
third curve point. Countability supplies this density; finiteness is unnecessary
for that particular choice. The proof extends the existing analytic incidence
atlas from segment incidences to proper incidences on the whole line.
-/

namespace Trefoil.Intrexagon
open Set Filter Metric TopologicalSpace
open scoped Topology

namespace IncidenceChart

noncomputable def residual {K : AnalyticKnot} (c : IncidenceChart K) (p : ℝ × ℝ) : Space :=
  K.curve (c.U p) - edge (K.curve p.1) (K.curve p.2) (c.Z p)

theorem analyticResidual {K : AnalyticKnot} (c : IncidenceChart K) :
    AnalyticOnNhd ℝ c.residual (c.I ×ˢ c.J) := by
  intro p hp
  exact ((K.analytic _ trivial).comp (c.analyticU p hp)).sub
    (((analyticAt_const.sub (c.analyticZ p hp)).fun_smul ((K.analytic _ trivial).comp analyticAt_fst)).add
      ((c.analyticZ p hp).fun_smul ((K.analytic _ trivial).comp analyticAt_snd)))

def exceptional {K : AnalyticKnot} (c : IncidenceChart K) := {a ∈ c.I | ∀ b ∈ c.J, c.residual (a,b)=0}

theorem countable_exceptional {K : AnalyticKnot} (c : IncidenceChart K) (np : ¬LiesInPlane K) :
    c.exceptional.Countable := by
  classical
  obtain ⟨a,ha,t,ht,nz⟩ : ∃ a ∈ c.I, ∃ t ∈ c.J, c.residual (a,t)≠0 := by
    by_contra! all
    exact np (incidence_rectangle_planar K c.openI c.nonemptyI c.openJ c.nonemptyJ c.U c.Z
      c.analyticU c.analyticZ c.proper (fun a ha t ht => sub_eq_zero.mp (all a ha t ht)))
  apply (countable_analytic_zeros (f := fun s => c.residual (s,t)) (I := c.I) _ c.connI ⟨a,ha,nz⟩).mono
  · exact fun _ h => ⟨h.1,h.2 t ht⟩
  · exact fun s hs => (c.analyticResidual (s,t) ⟨hs,ht⟩).comp (f := fun x : ℝ => (x,t))
      (analyticAt_id.prod analyticAt_const)

end IncidenceChart

/-- A secant endpoint is obstructed if its supporting line contains a third,
distinct original point. Source parameters may be anywhere on the periodic lift. -/
def obstructedSecants (K : AnalyticKnot) (a : ℝ) : Set ℝ :=
  {b | ∃ u z : ℝ, z ≠ 0 ∧ z ≠ 1 ∧
    K.curve u = edge (K.curve a) (K.curve b) z ∧ K.curve u ≠ K.curve a}

private theorem countable_tangent_secants (K : AnalyticKnot) (a : ℝ) :
    {b | ∃ u z : ℝ, z ≠ 0 ∧ K.curve u = edge (K.curve a) (K.curve b) z ∧
      endpointTangent K a u}.Countable := by
  let S (n : ℕ) : Set ℝ := ⋃ u ∈ {u ∈ Icc (-(n:ℝ)) (n:ℝ) | endpointTangent K a u},
    {b ∈ Icc (-(n:ℝ)) (n:ℝ) | ∃ c : ℝ, K.curve b = K.curve a+c • deriv K.curve u}
  have finite (n : ℕ) : (S n).Finite :=
    (finite_endpoint_tangents K a (-(n:ℝ)) (n:ℝ)).biUnion
      (fun u _ => finite_line_hits K (K.curve a) (deriv K.curve u) (-(n:ℝ)) (n:ℝ))
  apply (countable_iUnion (fun n => (finite n).countable)).mono
  rintro b ⟨u,z,zn,hit,c,tan⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max |u| |b|)
  have un := (le_max_left |u| |b|).trans_lt hn
  have bn := (le_max_right |u| |b|).trans_lt hn
  refine mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨u,⟨?_,c,tan⟩,?_,c/z,?_⟩⟩
  · exact ⟨(abs_lt.mp un).1.le,(abs_lt.mp un).2.le⟩
  · exact ⟨(abs_lt.mp bn).1.le,(abs_lt.mp bn).2.le⟩
  · have eq : z • (K.curve b-K.curve a)=c • deriv K.curve u := by
      rw [←tan,hit]; unfold edge; module
    have moved := congrArg (fun v : Space => z⁻¹ • v) eq
    rw [smul_smul,inv_mul_cancel₀ zn,one_smul,smul_smul] at moved
    rw [div_eq_inv_mul,←moved]
    abel

/-- Outside a countable set of centers, there are only countably many original
endpoints whose supporting secant contains a third original point. -/
theorem generic_countable_obstructed_secants (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad, (obstructedSecants K a).Countable := by
  classical
  obtain ⟨charts,count,covers⟩ := isOpen_iUnion_countable
    (fun c : IncidenceChart K => c.domain) (fun c => c.openDomain)
  let bad := ⋃ c ∈ charts, c.exceptional
  refine ⟨bad,count.biUnion (fun c _ => c.countable_exceptional np),?_⟩
  intro a outside
  let fiber (c : IncidenceChart K) := {b ∈ c.J | c.residual (a,b)=0}
  have small (c : IncidenceChart K) (hc : c∈charts) (ha : a∈c.I) :
      (fiber c).Countable := by
    have avoid : a∉c.exceptional := fun h => outside (mem_iUnion₂.mpr ⟨c,hc,h⟩)
    obtain ⟨b,hb,nz⟩ : ∃ b∈c.J, c.residual (a,b)≠0 := by
      by_contra! all
      exact avoid ⟨ha,all⟩
    apply countable_analytic_zeros (I:=c.J) _ c.connJ ⟨b,hb,nz⟩
    intro t ht
    exact (c.analyticResidual (a,t) ⟨ha,ht⟩).comp
      (f:=fun t : ℝ => (a,t)) (analyticAt_const.prod analyticAt_id)
  have selectedCountable : {c∈charts | a∈c.I}.Countable :=
    count.mono (fun _ h => h.1)
  have unionCountable : (⋃ c ∈ {c∈charts | a∈c.I}, fiber c).Countable :=
    selectedCountable.biUnion (fun c hc => small c hc.1 hc.2)
  apply (unionCountable.union (countable_tangent_secants K a)).mono
  rintro b ⟨u,z,z0,z1,hit,distinct⟩
  by_cases tang : endpointTangent K a u
  · exact Or.inr ⟨u,z,z0,hit,tang⟩
  · obtain ⟨c,mem⟩ := incidence_chart_of_distinct K distinct ⟨z0,z1⟩ hit tang
    have covered : (a,!₂[b,u,z])∈⋃ c : IncidenceChart K, c.domain := mem_iUnion.mpr ⟨c,mem⟩
    rw [←covers] at covered
    obtain ⟨d,hd,inside⟩ := mem_iUnion₂.mp covered
    have box := d.inBox _ inside
    exact Or.inl (mem_iUnion₂.mpr ⟨d,⟨hd,box.1⟩,box.2,
      sub_eq_zero.mpr (d.fits _ inside hit)⟩)

/-- The unobstructed choices are dense in the source parameter. -/
theorem dense_unobstructed_secants {K : AnalyticKnot} {a : ℝ}
    (countable : (obstructedSecants K a).Countable) :
    Dense (obstructedSecants K a)ᶜ := countable.dense_compl ℝ

/-- Every open source window contains an unobstructed endpoint satisfying any
open condition already true at its center. -/
theorem choose_unobstructed_endpoint {K : AnalyticKnot} {a f : ℝ}
    (countable : (obstructedSecants K a).Countable)
    {P : ℝ → Prop} (near : ∀ᶠ s in 𝓝 f, P s) :
    ∃ s, P s ∧ s ∉ obstructedSecants K a := by
  obtain ⟨s,hs,hP⟩ := ((mem_closure_iff_frequently.mp
    (dense_unobstructed_secants countable f)).and_eventually near).exists
  exact ⟨s,hP,hs⟩

end Trefoil.Intrexagon
