import TrexagonCompat
import Trefoil.TwoArcCircle
import PrivateGraphParameters
import NondevelopableTraceIsolation
import Trefoil.PreparedPrivateLinks

namespace Trefoil.OneHole.Extraction
open Set Topology GraphMetric
noncomputable section

theorem circle_of_simple_closure (K : AnalyticKnot) {a b : ℝ} (ab : a<b) (span : b<a+1)
    (sc : simpleClosure K a b) :
    ∃ f : AddCircle (3:ℝ) → Space, IsEmbedding f ∧ range f=closedArc K a b := by
  classical
  let α (e : Bool) (u : ℝ) := if e then edge (K.curve a) (K.curve b) u else sourceArcAt K (a,b) u
  have kc := K.analytic.contDiff (n:=2)
  have smooth (e : Bool) : ContDiff ℝ 2 (α e) := by
    cases e <;> dsimp [α,edge,sourceArcAt] <;> fun_prop
  let F : TwoArcFamily Unit := {
    arc := fun _ e => α e
    slope := fun _ e => deriv (α e)
    values := fun e => (smooth e).continuous.comp continuous_snd
    slopes := fun e => ((smooth e).continuous_deriv (by norm_num)).comp continuous_snd
    derivative := fun _ e s => (smooth e).contDiffAt.hasStrictDerivAt_deriv (x:=s) (by norm_num)
    joined := by rintro _ u (rfl|rfl) <;> simp [α,edge,sourceArcAt] }
  let par (u : Time) := (1-(u:ℝ))*a+(u:ℝ)*b
  have within (u : Time) : par u∈Icc a b := by
    dsimp [par]; constructor <;> nlinarith [u.property.1,u.property.2,
      mul_nonneg u.property.1 (sub_nonneg.mpr ab.le),mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr ab.le)]
  have injective := Nondevelopable.source_injective_on_short_interval K span
  have ne : K.curve a ≠ K.curve b := fun eq => ab.ne (injective ⟨le_rfl,ab.le⟩ ⟨ab.le,le_rfl⟩ eq)
  have inj : F.embeddedEdges () := by
    intro e
    cases e
    · intro u v eq
      have pr := injective (within u) (within v) eq
      apply Subtype.ext
      have d : ((u:ℝ)-v)*(b-a)=0 := by dsimp [par] at pr; linear_combination pr
      exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (sub_ne_zero.mpr ab.ne'))
    · intro u v eq
      exact Subtype.ext (Tangle.chord_parameter_injective ne eq)
  have ends : F.onlyJoins () := by
    intro s u eq
    have atEnd : u=0 ∨ u=1 := by
      by_contra! h
      have inner : 1-(u:ℝ)∈Ioo (0:ℝ) 1 :=
        ⟨sub_pos.mpr (lt_of_le_of_ne u.property.2 (fun e => h.2 (Subtype.ext e))),
         sub_lt_self _ (lt_of_le_of_ne u.property.1 (fun e => h.1 (Subtype.ext e.symm)))⟩
      exact disjoint_left.mp sc
        ⟨1-(u:ℝ),inner,(EndpointBall.revEdge _ _ _).trans eq.symm⟩ (mem_image_of_mem K.curve (within s))
    have su : s=u := inj false (eq.trans (F.joined () u atEnd).symm)
    exact ⟨su,su.symm ▸ atEnd⟩
  obtain ⟨f,emb,rng⟩ := F.embedded_circle inj ends
  refine ⟨f,emb,rng.trans ?_⟩
  change (⋃ e : Bool, range (fun v : Time => α e v))=closedArc K a b
  have both (g : Bool → Set Space) : (⋃ e, g e)=g false ∪ g true := by
    ext x
    simp only [mem_iUnion,mem_union,Bool.exists_bool]
  rw [both]
  change range ((sourceArcAt K (a,b)) ∘ ((↑) : Time → ℝ)) ∪
    range ((edge (K.curve a) (K.curve b)) ∘ ((↑) : Time → ℝ))=_
  rw [range_comp,range_comp,Subtype.range_coe,sourceArcAt_image K ab.le,Tangle.reversed_edge_image]
  rfl

end
end Trefoil.OneHole.Extraction
