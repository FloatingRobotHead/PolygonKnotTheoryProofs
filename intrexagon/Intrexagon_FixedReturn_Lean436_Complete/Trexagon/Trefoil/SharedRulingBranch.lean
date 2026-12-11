import Mathlib.Analysis.Calculus.MeanValue
import TrexagonCompat
import Trefoil.SupportingLineBranch
import Trefoil.GenericContacts

namespace Trefoil
open Set Metric Filter TopologicalSpace
open scoped Topology

private def lineHit (K : AnalyticKnot) (v : ℝ × Space) :=
  K.curve (v.2 1) = edge (K.curve v.1) (K.curve (v.2 0)) (v.2 2)

private structure RulingChart (K : AnalyticKnot) where
  I : Set ℝ
  op : IsOpen I
  convex : Convex ℝ I
  b : ℝ → Space
  analytic : AnalyticOnNhd ℝ b I
  hit : ∀ h ∈ I, lineHit K (h,b h)
  tube : Set (ℝ × Space)
  openTube : IsOpen tube
  project : ∀ v ∈ tube, v.1 ∈ I
  identifies : ∀ v ∈ tube, lineHit K v → b v.1 = v.2

private theorem exists_chart (K : AnalyticKnot) {a : ℝ} {p : Space}
    (nz : p 2 ≠ 0) (pt : lineHit K (a,p)) (tr : transverseHit K a (p 0) (p 1)) :
    ∃ c : RulingChart K, (a,p) ∈ c.tube := by
  obtain ⟨b,an,_,hits,unique⟩ := transverse_supporting_line_branch K a p nz pt tr
  obtain ⟨δ,dp,ballOK⟩ := Metric.mem_nhds_iff.mp (an.eventually_analyticAt.and hits)
  obtain ⟨V,sub,ov,mem⟩ := _root_.mem_nhds_iff.mp unique
  exact ⟨⟨ball a δ,isOpen_ball,convex_ball ..,b,fun _ h => (ballOK h).1,
    fun _ h => (ballOK h).2, V ∩ Prod.fst ⁻¹' ball a δ,
    ov.inter (isOpen_ball.preimage continuous_fst),fun _ h => h.2,
    fun _ h hit => (sub h.1 hit).symm⟩,mem,(show (a,p).1 ∈ ball a δ from mem_ball_self dp)⟩

private def coincidenceExceptions {K : AnalyticKnot} (c d : RulingChart K) :=
  {a ∈ c.I ∩ d.I | c.b a 0 = d.b a 0 ∧ ¬ ∀ᶠ h in 𝓝 a, c.b h 0 = d.b h 0}

private theorem coincidenceExceptions_countable {K : AnalyticKnot} (c d : RulingChart K) :
    (coincidenceExceptions c d).Countable := by
  classical
  let I := c.I ∩ d.I
  by_cases all : ∀ a ∈ I, c.b a 0 = d.b a 0
  · have empty : coincidenceExceptions c d = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have near : ∀ᶠ h in 𝓝 a, h ∈ I := (c.op.inter d.op).mem_nhds ha.1
      exact ha.2.2 (near.mono all)
    rw [empty]; exact countable_empty
  push_neg at all
  obtain ⟨k,hk,diff⟩ := all
  let v : Space := EuclideanSpace.single 0 1
  have nonzero : v ≠ 0 := by intro h; simpa [v] using! congrArg (fun x : Space => x 0) h
  let f (h : ℝ) := (c.b h 0 - d.b h 0) • v
  let obs := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have an : AnalyticOnNhd ℝ f I := fun a ha =>
    (((obs.analyticAt _).comp (c.analytic a ha.1)).sub
      ((obs.analyticAt _).comp (d.analytic a ha.2))).fun_smul analyticAt_const
  apply (countable_analytic_zeros an (c.convex.inter d.convex).isPreconnected
    ⟨k,hk,smul_ne_zero (sub_ne_zero.mpr diff) nonzero⟩).mono
  intro a ha
  exact ⟨ha.1,by change (c.b a 0 - d.b a 0) • v = 0; rw [ha.2.1, sub_self, zero_smul]⟩

def TracksTransverseHits (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∃ endpoint : ℝ → ℝ,
      endpoint a = t ∧ AnalyticAt ℝ endpoint a ∧
      ∀ p : Space, p 0 = t → p 2 ≠ 0 →
        K.curve (p 1) = edge (K.curve a) (K.curve t) (p 2) → transverseHit K a t (p 1) →
        ∃ b : ℝ → Space, b a = p ∧ AnalyticAt ℝ b a ∧
          (∀ᶠ h in 𝓝 a, b h 0 = endpoint h ∧
            K.curve (b h 1) = edge (K.curve h) (K.curve (endpoint h)) (b h 2)) ∧
          (∀ᶠ v : ℝ × Space in 𝓝 (a,p), K.curve (v.2 1) =
            edge (K.curve v.1) (K.curve (v.2 0)) (v.2 2) → v.2 = b v.1)

theorem generic_common_transverse_ruling (K : AnalyticKnot) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad, ∀ t, TracksTransverseHits K a t := by
  classical
  obtain ⟨charts,count,covers⟩ := isOpen_iUnion_countable (fun c : RulingChart K => c.tube)
    (fun c => c.openTube)
  let bad := ⋃ c ∈ charts, ⋃ d ∈ charts, coincidenceExceptions c d
  refine ⟨bad,count.biUnion (fun c _ => count.biUnion (fun d _ => coincidenceExceptions_countable c d)),?_⟩
  intro a avoid t
  let atTime (p : Space) := p 0 = t ∧ p 2 ≠ 0 ∧ lineHit K (a,p) ∧ transverseHit K a t (p 1)
  have chart (p : Space) (hp : atTime p) : ∃ c ∈ charts, (a,p) ∈ c.tube := by
    obtain ⟨c,mem⟩ := exists_chart K hp.2.1 hp.2.2.1 (hp.1.symm ▸ hp.2.2.2)
    obtain ⟨d,hd,hv⟩ := mem_iUnion₂.mp (covers.symm ▸ (mem_iUnion.mpr ⟨c,mem⟩ : (a,p) ∈ ⋃ c : RulingChart K, c.tube))
    exact ⟨d,hd,hv⟩
  by_cases any : ∃ p, atTime p
  swap
  · refine ⟨fun _ => t,rfl,analyticAt_const,?_⟩
    exact fun p h nz hit tr => (any ⟨p,h,nz,by simpa only [lineHit,h] using! hit,tr⟩).elim
  obtain ⟨p₀,h₀⟩ := any
  obtain ⟨c,hc,mem⟩ := chart p₀ h₀
  have ca := c.project _ mem
  have val : c.b a 0 = t := (congrArg (fun x : Space => x 0) (c.identifies _ mem h₀.2.2.1)).trans h₀.1
  refine ⟨fun h => c.b h 0,val,((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).analyticAt _).comp
    (c.analytic a ca),?_⟩
  intro p hp nz hit tr
  have h : atTime p := ⟨hp,nz,by simpa only [lineHit,hp] using! hit,tr⟩
  obtain ⟨d,hd,mem'⟩ := chart p h
  have da := d.project _ mem'
  have idp := d.identifies _ mem' h.2.2.1
  have eq : d.b a 0 = c.b a 0 := (congrArg (fun x : Space => x 0) idp).trans (hp.trans val.symm)
  have shared : ∀ᶠ s in 𝓝 a, d.b s 0 = c.b s 0 := by
    apply Classical.byContradiction
    intro miss
    have exception : a ∈ coincidenceExceptions d c := ⟨⟨da,ca⟩,eq,miss⟩
    exact avoid (mem_iUnion₂.mpr ⟨d,hd,mem_iUnion₂.mpr ⟨c,hc,exception⟩⟩)
  refine ⟨d.b,idp,d.analytic _ da,?_,?_⟩
  · filter_upwards [shared,d.op.mem_nhds da] with s eqs hs
    exact ⟨eqs,by rw [← eqs]; exact d.hit s hs⟩
  · filter_upwards [d.openTube.mem_nhds mem'] with v hv
    exact fun hit => (d.identifies v hv hit).symm

def RegularRulingSpeeds (K : AnalyticKnot) (a : ℝ) : Prop :=
  ∀ (b : ℝ → Space), ContinuousAt b a → b a 2 ≠ 0 →
    transverseHit K a (b a 0) (b a 1) →
    (∀ᶠ s in 𝓝 a, K.curve (b s 1) = edge (K.curve s) (K.curve (b s 0)) (b s 2)) →
    ∀ j, deriv (fun s => b s j) a ≠ 0 ∨ ∀ᶠ s in 𝓝 a, b s j = b a j

private def criticalSpeeds {K : AnalyticKnot} (c : RulingChart K) (j : Fin 3) : Set ℝ :=
  {a ∈ c.I | deriv (fun s => c.b s j) a = 0 ∧ ¬ ∀ᶠ s in 𝓝 a, c.b s j = c.b a j}

private theorem criticalSpeeds_countable {K : AnalyticKnot} (c : RulingChart K) (j : Fin 3) :
    (criticalSpeeds c j).Countable := by
  let f (s : ℝ) := c.b s j
  have an : AnalyticOnNhd ℝ f c.I := fun s hs =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticAt _).comp (c.analytic s hs)
  by_cases flat : ∀ s ∈ c.I, deriv f s = 0
  · have empty : criticalSpeeds c j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s h
      apply h.2.2
      filter_upwards [c.op.mem_nhds h.1] with x hx
      exact c.op.is_const_of_deriv_eq_zero c.convex.isPreconnected
        (fun y hy => (an y hy).differentiableAt.differentiableWithinAt) flat hx h.1
    rw [empty]; exact countable_empty
  push_neg at flat
  obtain ⟨s,hs,nz⟩ := flat
  let v : Space := EuclideanSpace.single 0 1
  have nv : v ≠ 0 := by intro h; simpa [v] using! congrArg (fun x : Space => x 0) h
  have da : AnalyticOnNhd ℝ (fun x => deriv f x • v) c.I :=
    fun x hx => (an x hx).deriv.fun_smul analyticAt_const
  apply (countable_analytic_zeros da c.convex.isPreconnected ⟨s,hs,smul_ne_zero nz nv⟩).mono
  intro a ha
  exact ⟨ha.1,by rw [show deriv f a = 0 from ha.2.1,zero_smul]⟩

theorem generic_regular_ruling_speeds (K : AnalyticKnot) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad, RegularRulingSpeeds K a := by
  classical
  obtain ⟨charts,count,covers⟩ := isOpen_iUnion_countable (fun c : RulingChart K => c.tube)
    (fun c => c.openTube)
  let bad := ⋃ c ∈ charts, ⋃ j, criticalSpeeds c j
  refine ⟨bad,count.biUnion (fun c _ => countable_iUnion (criticalSpeeds_countable c)),?_⟩
  intro a good b cb nz tr inc j
  obtain ⟨d,hd⟩ := exists_chart K nz inc.self_of_nhds tr
  obtain ⟨c,hc,mem⟩ := mem_iUnion₂.mp (covers.symm ▸
    (mem_iUnion.mpr ⟨d,hd⟩ : (a,b a) ∈ ⋃ c : RulingChart K, c.tube))
  have germ : ∀ᶠ x in 𝓝 a, c.b x = b x := by
    have cont : ContinuousAt (fun x => (x,b x)) a := continuousAt_id.prodMk cb
    filter_upwards [cont.eventually (c.openTube.mem_nhds mem),inc] with x hx line
    exact c.identifies _ hx line
  have coord : (fun x => c.b x j) =ᶠ[𝓝 a] (fun x => b x j) :=
    germ.mono (fun x eq => congrArg (fun p : Space => p j) eq)
  by_cases speed : deriv (fun x => b x j) a = 0
  · right
    have stationary : ∀ᶠ x in 𝓝 a, c.b x j = c.b a j := by
      by_contra miss
      exact good (mem_iUnion₂.mpr ⟨c,hc,mem_iUnion.mpr ⟨j,c.project _ mem,coord.deriv_eq.trans speed,miss⟩⟩)
    have base := coord.self_of_nhds
    filter_upwards [coord,stationary] with x eq hx
    exact eq.symm.trans (hx.trans base)
  · exact Or.inl speed

end Trefoil
