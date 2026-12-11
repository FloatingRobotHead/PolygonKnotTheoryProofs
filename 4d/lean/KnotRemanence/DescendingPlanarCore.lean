module

public import KnotRemanence.DescendingLiftIsotopy
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {J : Type*} (C : PlanarPairedCurve J) (singular : J → Bool)

/-- The planar part of the descending condition. The height condition
is recorded separately by `CompatibleHeights`. -/
def PlanarPairedCurve.FirstVisitClear : Prop :=
  ∀ j, singular j = false → ∀ e : Bool, ∀ k, singular k = true →
    C.endpoints (j,e) < C.endpoints (k,false) →
    ∃ i, singular i = true ∧ ∃ f : Bool,
      C.endpoints (j,e) < C.endpoints (i,f) ∧ C.endpoints (i,f) < C.endpoints (k,false)

/-- Portion ending at a first singular visit, beginning at the previous
singular visit or at the chosen initial parameter. -/
def PlanarPairedCurve.incomingCoreArc (r : ℝ) (k : J) : Set ℝ :=
  Icc r (C.endpoints (k,false)) ∩
    ⋂ i : J, ⋂ f : Bool, ⋂ (_ : singular i = true),
      ⋂ (_ : C.endpoints (i,f) < C.endpoints (k,false)), Ici (C.endpoints (i,f))

/-- The first-visit arcs with both visits to every singular vertex.
These are the pieces before first visits that form the descending tree. -/
def PlanarPairedCurve.planarCore (r : ℝ) : Set ℝ :=
  (⋃ k : {k : J // singular k = true}, C.incomingCoreArc singular r k.1) ∪
    range (fun i : {k : J // singular k = true} × Bool => C.endpoints (i.1.1,i.2))

theorem PlanarPairedCurve.incomingCoreArc_compact (r : ℝ) (k : J) :
    IsCompact (C.incomingCoreArc singular r k) :=
  isCompact_Icc.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Ici)

theorem PlanarPairedCurve.planarCore_compact [Finite J] (r : ℝ) :
    IsCompact (C.planarCore singular r) := by
  unfold PlanarPairedCurve.planarCore
  exact (isCompact_iUnion fun k : {k : J // singular k = true} =>
     C.incomingCoreArc_compact singular r k.1).union (finite_range _).isCompact

theorem PlanarPairedCurve.endpoint_mem_planarCore (r : ℝ) {i : J}
    (hi : singular i = true) (e : Bool) :
    C.endpoints (i,e) ∈ C.planarCore singular r :=
  Or.inr ⟨(⟨i,hi⟩,e),rfl⟩

theorem PlanarPairedCurve.ordinary_endpoint_not_mem_planarCore
    (h : C.FirstVisitClear singular) (r : ℝ) {j : J} (hj : singular j = false) (e : Bool) :
    C.endpoints (j,e) ∉ C.planarCore singular r := by
  rintro (hm | ⟨⟨i,f⟩,he⟩)
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    have hn : C.endpoints (j,e) ≠ C.endpoints (k.1,false) := by
      intro he
      have hlabel : j = k.1 := congrArg Prod.fst (C.injective_endpoints he)
      rw [hlabel,k.2] at hj
      contradiction
    have hlt := lt_of_le_of_ne hk.1.2 hn
    obtain ⟨i,hi,f,h₁,h₂⟩ := h j hj e k.1 k.2 hlt
    have hc := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hk.2 i) f) hi) h₂
    exact (not_le_of_gt h₁) hc
  · have hlabel : i.1 = j := congrArg Prod.fst (C.injective_endpoints he)
    exact Bool.noConfusion (i.2.symm.trans (hlabel ▸ hj))

/-- The planar projection on the core identifies precisely the equal
parameters and the two visits to each singular vertex. -/
theorem PlanarPairedCurve.planarCore_fibers (h : C.FirstVisitClear singular)
    (r : ℝ) {x y : ℝ} (hx : x ∈ C.planarCore singular r) :
    C.curve x = C.curve y ↔ x = y ∨
      ∃ j e, singular j = true ∧ x = C.endpoints (j,e) ∧ y = C.endpoints (j,!e) := by
  constructor
  · intro hxy
    by_cases he : x = y
    · exact Or.inl he
    · obtain ⟨j,e,hx',hy'⟩ := C.complete _ _ he hxy
      refine Or.inr ⟨j,e,?_,hx',hy'⟩
      cases hj : singular j
      · exact (C.ordinary_endpoint_not_mem_planarCore singular h r hj e (hx' ▸ hx)).elim
      · rfl
  · rintro (rfl | ⟨j,e,-,rfl,rfl⟩)
    · rfl
    · cases e
      · exact C.paired j
      · exact (C.paired j).symm

/-- The abstract planar core identifies the two visits to each singular
vertex. Its identification relation is independent of the projected shape. -/
def PlanarPairedCurve.planarCoreSetoid (h : C.FirstVisitClear singular) (r : ℝ) :
    Setoid (C.planarCore singular r) where
  r x y := x.1 = y.1 ∨
    ∃ j e, singular j = true ∧ x.1 = C.endpoints (j,e) ∧ y.1 = C.endpoints (j,!e)
  iseqv := by
    have hr (x y : C.planarCore singular r) := C.planarCore_fibers singular h r (y := y.1) x.2
    exact ⟨fun _ => Or.inl rfl,fun hxy => (hr _ _).mp ((hr _ _).mpr hxy).symm,
      fun hxy hyz => (hr _ _).mp (((hr _ _).mpr hxy).trans ((hr _ _).mpr hyz))⟩

/-- Projection embeds the abstract compact core in the plane. No
ordinary crossing survives in its identification relation. -/
def PlanarPairedCurve.planarCoreHomeomorph [Finite J]
    (h : C.FirstVisitClear singular) (r : ℝ) :
    Quotient (C.planarCoreSetoid singular h r) ≃ₜ (C.curve '' C.planarCore singular r) := by
  let S := C.planarCore singular r
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (C.planarCore_compact singular r)
  let f : S → (C.curve '' S) := fun x => ⟨C.curve x.1,x.1,x.2,rfl⟩
  have hf : Continuous f := (C.continuous.comp continuous_subtype_val).subtype_mk _
  let R := C.planarCoreSetoid singular h r
  have he (x y : S) : f x = f y ↔ R.r x y := by
    rw [Subtype.ext_iff]
    exact C.planarCore_fibers singular h r x.2
  let F : Quotient R → (C.curve '' S) := Quotient.lift f (fun x y hxy => (he x y).2 hxy)
  have hF : Continuous F := hf.quotient_lift _
  have hi : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun hxy => Quotient.sound ((he _ _).mp hxy)
  have hs : Function.Surjective F := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨Quotient.mk R ⟨x,hx⟩,rfl⟩
  exact (show Continuous (Equiv.ofBijective F ⟨hi,hs⟩) from hF).homeoOfEquivCompactToT2

end
end KnotRemanence
