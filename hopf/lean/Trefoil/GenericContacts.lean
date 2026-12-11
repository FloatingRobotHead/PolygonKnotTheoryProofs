import TrexagonCompat
import Trefoil.IncidenceChart

namespace Trefoil
open Set Filter Metric TopologicalSpace
open scoped Topology

theorem countable_analytic_zeros {f : ℝ → Space} {I : Set ℝ} (A : AnalyticOnNhd ℝ f I)
    (connected : IsPreconnected I) (nonzero : ∃ a ∈ I, f a≠0) :
    {a ∈ I | f a=0}.Countable := by
  classical
  let S := {a ∈ I | f a=0}
  have iso (a : S) : ∃ r>0, ∀ s ∈ ball a.val r, s∈S → s=a.val := by
    have ne := (A a.val a.property.1).eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun eq =>
      let h := A.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected a.property.1 eq
      nonzero.elim fun t ⟨ht,H⟩ => H (h ht))
    obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ne)
    exact ⟨r,hr,fun t ht h => Classical.byContradiction fun diff => (near ht diff) h.2⟩
  choose r positive alone using iso
  obtain ⟨T,count,covers⟩ := isOpen_iUnion_countable (fun a : S => ball a.val (r a)) (fun _ => isOpen_ball)
  apply (count.image (fun a : S => a.val)).mono
  intro a ha
  let p : S := ⟨a,ha⟩
  have mem : a ∈ ⋃ q : S, ball q.val (r q) := mem_iUnion.mpr ⟨p,mem_ball_self (positive p)⟩
  rw [←covers] at mem
  obtain ⟨q,hq,inside⟩ := mem_iUnion₂.mp mem
  exact ⟨q,hq,(alone q a inside ha).symm⟩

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

theorem exceptional_of_limit {K : AnalyticKnot} (c : IncidenceChart K) {a b u z : ℝ}
    (inChart : (a,!₂[b,u,z]) ∈ c.domain)
    (cl : (!₂[b,u,z] : Space) ∈ closure {p : Space | p 0≠b ∧
      K.curve (p 1)=edge (K.curve a) (K.curve (p 0)) (p 2)}) : a∈c.exceptional := by
  obtain ⟨aI,bJ⟩ := c.inBox _ inChart
  let G (s : ℝ) := c.residual (a,s)
  have A : AnalyticOnNhd ℝ G c.J := fun t ht => (c.analyticResidual (a,t) ⟨aI,ht⟩).comp
    (f := fun x : ℝ => (a,x)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨p,H,P⟩ := mem_closure_iff_seq_limit.mp cl
  have T : Tendsto (fun n => p n 0) atTop (𝓝 b) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.continuousAt.tendsto.comp P)
  have punct : Tendsto (fun n => p n 0) atTop (𝓝[≠] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨T,Eventually.of_forall (fun n => (H n).1)⟩
  have Q : Tendsto (fun n => (a,p n)) atTop (𝓝 (a,!₂[b,u,z])) := tendsto_const_nhds.prodMk_nhds P
  have hits : ∀ᶠ n in atTop, G (p n 0)=0 := (Q.eventually (c.openDomain.mem_nhds inChart)).mono
    (fun n h => sub_eq_zero.mpr (c.fits (a,p n) h (H n).2))
  exact ⟨aI,fun t ht => A.eqOn_zero_of_preconnected_of_frequently_eq_zero c.connJ bJ (punct.frequently hits.frequently) ht⟩

end IncidenceChart

theorem generic_empty_contact_interior (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      interior {t ∈ Ioo a (a+1) | contact K a t}=∅ := by
  classical
  obtain ⟨charts,count,covers⟩ := isOpen_iUnion_countable (fun c : IncidenceChart K => c.domain)
    (fun c => c.openDomain)
  refine ⟨⋃ c ∈ charts, c.exceptional,count.biUnion (fun c _ => c.countable_exceptional np),?_⟩
  intro a ha avoid exposed
  let C := {t ∈ Ioo a (a+1) | contact K a t}
  by_contra nonempty
  obtain ⟨t,ht⟩ := Set.nonempty_iff_ne_empty.mpr (show interior C ≠ ∅ from nonempty)
  let B := {b ∈ Icc a (a+1) | endpointTangent K a b} ∪ {b ∈ Ioo a (a+1) | spectatorTangentTime K a b}
  have finite : B.Finite := (finite_endpoint_tangents K a a (a+1)).union (finite_spectator_tangent_times K a)
  obtain ⟨b,clean,bin⟩ := (finite.countable.dense_compl ℝ).exists_mem_open (U := interior C) isOpen_interior ⟨t,ht⟩
  have I : b∈Ioo a (a+1) := (show b∈C from interior_subset bin).1
  have near : ∀ᶠ s in 𝓝 b, s∈C := mem_interior_iff_mem_nhds.mp bin
  have punct : ∀ᶠ s in 𝓝[≠] b, s∈({b}ᶜ : Set ℝ) ∧ s∈C :=
    inter_mem self_mem_nhdsWithin (near.filter_mono nhdsWithin_le_nhds)
  have cl : b ∈ closure {s ∈ Ioo a (a+1) | s∈({b}ᶜ : Set ℝ) ∧ contact K a s} :=
    mem_closure_iff_frequently.mpr ((punct.frequently.filter_mono nhdsWithin_le_nhds).mono
      (fun _ ⟨diff,h⟩ => ⟨h.1,diff,h.2⟩))
  obtain ⟨u,hu,z,hz,E,H⟩ | ⟨tan,_⟩ := lift_contact_limit K {b}ᶜ ha exposed I cl
  · have reg : ¬endpointTangent K a u := fun tang => clean (Or.inr ⟨I,u,hu,z,hz,E,tang⟩)
    obtain ⟨c,mem⟩ := incidence_chart_exists K ha I hu hz E reg
    have covered : (a,!₂[b,u,z]) ∈ ⋃ c : IncidenceChart K, c.domain := mem_iUnion.mpr ⟨c,mem⟩
    rw [←covers] at covered
    obtain ⟨chart,hchart,hp⟩ := mem_iUnion₂.mp covered
    exact avoid (mem_iUnion₂.mpr ⟨chart,hchart,chart.exceptional_of_limit hp H⟩)
  · exact clean (Or.inl ⟨Ioo_subset_Icc_self I,tan⟩)

theorem generic_finite_contacts (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      {t ∈ Ioo a (a+1) | contact K a t}.Finite := by
  obtain ⟨B,fin,test⟩ := generic_finite_iff_empty_interior K np
  obtain ⟨D,count,empty⟩ := generic_empty_contact_interior K np
  exact ⟨B ∪ D,fin.countable.union count,fun a ha h sup =>
    (test a ha (fun x => h (Or.inl x)) sup).mpr (empty a ha (fun x => h (Or.inr x)) sup)⟩

end Trefoil
