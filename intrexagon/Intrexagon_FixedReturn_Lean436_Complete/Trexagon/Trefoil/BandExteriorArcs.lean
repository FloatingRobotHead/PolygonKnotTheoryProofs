import TrexagonCompat
import MarkedChordBandTrace

namespace Trefoil.Tangle
open Set Filter Metric Topology
open scoped Topology
noncomputable section

local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private noncomputable def outerParameter (t : Time) : AddCircle (3 : ℝ) :=
  ((2*t.val-1 : ℝ) : AddCircle (3 : ℝ))

private noncomputable def capParameter (u : Time) : AddCircle (3 : ℝ) :=
  ((1+u.val : ℝ) : AddCircle (3 : ℝ))

private theorem outer_mem (t : Time) : 2*t.val-1 ∈ Ico (-1:ℝ) (-1+3) := by
  constructor <;> linarith [t.property.1,t.property.2]

private theorem outer_embedding : IsEmbedding outerParameter := by
  have c : Continuous outerParameter := (AddCircle.continuous_mk' (3:ℝ)).comp
    (show Continuous (fun t : Time => 2*t.val-1) by fun_prop)
  apply (c.isClosedEmbedding ?_).isEmbedding
  intro t v eq
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (outer_mem t) (outer_mem v)).mp eq
  apply Subtype.ext
  linarith

private theorem outer_cap_endpoints :
    outerParameter 0=capParameter 1 ∧ outerParameter 1=capParameter 0 := by
  constructor
  · change (((2*0-1 : ℝ) : AddCircle (3:ℝ)))=((1+1:ℝ) : AddCircle (3:ℝ))
    convert! (
      (AddCircle.coe_add_period (3:ℝ) (-1)).symm) using 1 <;> norm_num
  · unfold outerParameter capParameter
    norm_num

private theorem outer_cap_incidence (t u : Time) :
    outerParameter t=capParameter u ↔ (t=0 ∧ u=1) ∨ (t=1 ∧ u=0) := by
  constructor
  · intro h
    by_cases last : u=1
    · subst u
      exact .inl ⟨outer_embedding.injective (h.trans outer_cap_endpoints.1.symm),rfl⟩
    · have lt : u.val<1 := lt_of_le_of_ne u.property.2 (fun eq => last (Subtype.ext eq))
      have hm : 1+u.val ∈ Ico (-1:ℝ) (-1+3) := ⟨by linarith [u.property.1],by linarith⟩
      have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (outer_mem t) hm).mp h
      exact .inr ⟨Subtype.ext (by change t.val=1; linarith [t.property.2,u.property.1]),
        Subtype.ext (by change u.val=0; linarith [t.property.2,u.property.1])⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact outer_cap_endpoints.1
    · exact outer_cap_endpoints.2

private theorem outer_or_cap (q : AddCircle (3 : ℝ)) :
    q∈range outerParameter ∪ range capParameter := by
  let e := AddCircle.equivIco (3:ℝ) (-1)
  let x := (e q).val
  have repr : ((x:ℝ) : AddCircle (3:ℝ))=q := e.symm_apply_apply q
  have bounds : x∈Ico (-1:ℝ) (-1+3) := (e q).property
  by_cases low : x≤1
  · let t : Time := ⟨(x+1)/2,⟨by linarith [bounds.1],by linarith⟩⟩
    exact .inl ⟨t,(congrArg (fun a : ℝ => (a : AddCircle (3:ℝ)))
      (show 2*t.val-1=x by dsimp [t]; ring)).trans repr⟩
  · let u : Time := ⟨x-1,⟨by linarith,by linarith [bounds.2]⟩⟩
    exact .inr ⟨u,(congrArg (fun a : ℝ => (a : AddCircle (3:ℝ)))
      (show 1+u.val=x by dsimp [u]; ring)).trans repr⟩

private theorem triangle_cap (A B G : Time → Space) (join : B 1=G 0) (u : Time) :
    triangleCircle A B G (capParameter u)=B u := by
  have mem : 1+u.val ∈ Ico (0:ℝ) 3 := ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
  unfold triangleCircle capParameter
  rw [AddCircle.liftIco_zero_coe_apply mem]
  by_cases top : u=1
  · subst u
    norm_num
    exact join.symm
  · have lt : u.val<1 := lt_of_le_of_ne u.property.2 (fun eq => top (Subtype.ext eq))
    simp only [if_neg (show ¬2≤1+u.val by linarith),if_pos (show 1≤1+u.val by linarith [u.property.1]),
      add_sub_cancel_left]
    exact congrArg B (projIcc_of_mem _ u.property)

private theorem same_component {X : Type*} {S : Bool → Set X} (dis : Disjoint (S false) (S true))
    {e d : Bool} {x : X} (he : x∈S e) (hd : x∈S d) : e=d := by
  cases e <;> cases d
  · rfl
  · exact (disjoint_left.mp dis he hd).elim
  · exact (disjoint_left.mp dis hd he).elim
  · rfl

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

noncomputable def exteriorArc (s : ℝ) (side : Bool) : Time → Space :=
  C.smoothingCircle s side ∘ outerParameter

private theorem cap_evaluation :
    ∀ᶠ s in 𝓝 E.b, ∀ side u,
      C.smoothingCircle s side (capParameter u)=C.endCap s (face side) u := by
  filter_upwards [C.smoothingLeg_glue] with s glue
  intro side u
  exact triangle_cap _ _ _ (glue side 1) u

theorem exterior_arcs_of_surgery :
    ∀ᶠ s in 𝓝[≠] E.b,
      (∀ e, IsEmbedding (C.exteriorArc s e) ∧
        C.exteriorArc s e 0=C.endCap s (face e) 1 ∧ C.exteriorArc s e 1=C.endCap s (face e) 0 ∧
        range (C.exteriorArc s e)=E.D.family s ∩ range (C.smoothingCircle s e) ∧
        range (C.smoothingCircle s e)=range (C.exteriorArc s e) ∪ range (C.endCap s (face e))) ∧
      Disjoint (range (C.exteriorArc s false)) (range (C.exteriorArc s true)) := by
  filter_upwards [C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds,
    C.cap_evaluation.filter_mono nhdsWithin_le_nhds,C.endCap_meets_family.filter_mono nhdsWithin_le_nhds,
    C.smoothingCircles_bandSurgery] with s tr eval hits surgery
  have incl (e : Bool) : range (C.exteriorArc s e) ⊆ range (C.smoothingCircle s e) :=
    range_comp_subset_range _ _
  refine ⟨?_,tr.2.mono (incl false) (incl true)⟩
  intro e
  have first : C.exteriorArc s e 0=C.endCap s (face e) 1 :=
    (congrArg (C.smoothingCircle s e) outer_cap_endpoints.1).trans (eval e 1)
  have last : C.exteriorArc s e 1=C.endCap s (face e) 0 :=
    (congrArg (C.smoothingCircle s e) outer_cap_endpoints.2).trans (eval e 0)
  have cover : range (C.smoothingCircle s e)=range (C.exteriorArc s e) ∪ range (C.endCap s (face e)) := by
    apply Subset.antisymm
    · rintro _ ⟨q,rfl⟩
      rcases outer_or_cap q with ⟨t,rfl⟩|⟨u,rfl⟩
      · exact .inl ⟨t,rfl⟩
      · exact .inr ⟨u,(eval e u).symm⟩
    · exact union_subset (incl e) (by rintro _ ⟨u,rfl⟩; exact ⟨_,eval e u⟩)
  refine ⟨(tr.1 e).1.comp outer_embedding,first,last,?_,cover⟩
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    have onCircle := incl e (mem_range_self t)
    have onUnion : C.exteriorArc s e t ∈ range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) := by
      cases e
      · exact .inl onCircle
      · exact .inr onCircle
    refine ⟨?_,onCircle⟩
    rw [←surgery] at onUnion
    rcases onUnion with ⟨onKnot,_⟩|⟨⟨z,u⟩,ends,eq⟩
    · exact onKnot
    · let d : Bool := decide (z=0)
      have faceZ : face d=z := by
        rcases ends with h|h <;> change z=_ at h <;> subst z <;> norm_num [d,face]
      have capEq : C.endCap s (face d) u=C.exteriorArc s e t := by
        rw [faceZ]; exact eq
      have both : C.exteriorArc s e t∈range (C.smoothingCircle s d) :=
        ⟨_,(eval d u).trans capEq⟩
      have same : d=e := same_component (S := fun i => range (C.smoothingCircle s i)) tr.2 both onCircle
      rw [same] at capEq
      have param : outerParameter t=capParameter u :=
        (tr.1 e).1.injective (capEq.symm.trans (eval e u).symm)
      rw [←capEq]
      exact (hits e u).mpr ((outer_cap_incidence t u).mp param |>.elim
        (fun h => .inr h.2) (fun h => .inl h.2))
  · rintro x ⟨inKnot,inCircle⟩
    rw [cover] at inCircle
    rcases inCircle with ext | ⟨u,rfl⟩
    · exact ext
    · rcases (hits e u).mp inKnot with rfl|rfl
      · exact ⟨1,last⟩
      · exact ⟨0,first⟩

end MarkedCrossingChart
end
end Trefoil.Tangle
