module

public import KnotRemanence.PolygonSimplicity
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Only cyclic endpoint identifications are made; interior edge points remain distinct. -/
def edgeNormalize {I : Type*} (next : I ≃ I) (x : I × unitInterval) : I × unitInterval :=
  if x.2 = 1 then (next x.1, 0) else x

def cyclicEdgeSetoid {I : Type*} (next : I ≃ I) : Setoid (I × unitInterval) :=
  Setoid.ker (edgeNormalize next)

/-- The topological realization of the cyclic edge list. -/
def CyclicEdgeDomain {I : Type*} (next : I ≃ I) := Quotient (cyclicEdgeSetoid next)

instance {I : Type*} [TopologicalSpace I] (next : I ≃ I) :
    TopologicalSpace (CyclicEdgeDomain next) := inferInstanceAs (TopologicalSpace (Quotient _))

instance {I : Type*} [TopologicalSpace I] [CompactSpace I] (next : I ≃ I) :
    CompactSpace (CyclicEdgeDomain next) := inferInstanceAs (CompactSpace (Quotient _))

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def CyclicPolygon.edgeEval (P : CyclicPolygon I E) (x : I × unitInterval) : E :=
  AffineMap.lineMap (P.point x.1) (P.point (P.next x.1)) x.2.val

theorem CyclicPolygon.edgeEval_normalize (P : CyclicPolygon I E) (x : I × unitInterval) :
    P.edgeEval (edgeNormalize P.next x) = P.edgeEval x := by
  by_cases h : x.2 = 1
  · simp [edgeNormalize, edgeEval, h]
  · simp [edgeNormalize, h]

theorem CyclicPolygon.edgeEval_compatible (P : CyclicPolygon I E)
    (x y : I × unitInterval) (h : cyclicEdgeSetoid P.next x y) : P.edgeEval x = P.edgeEval y := by
  change edgeNormalize P.next x = edgeNormalize P.next y at h
  rw [← P.edgeEval_normalize x, ← P.edgeEval_normalize y, h]

def CyclicPolygon.realization (P : CyclicPolygon I E) : CyclicEdgeDomain P.next → E :=
  Quotient.lift P.edgeEval P.edgeEval_compatible

theorem CyclicPolygon.realization_mk (P : CyclicPolygon I E) (x : I × unitInterval) :
    P.realization (Quotient.mk (cyclicEdgeSetoid P.next) x) = P.edgeEval x := rfl

theorem CyclicPolygon.edgeEval_eq_iff (P : CyclicPolygon I E) (hp : P.HasSimpleEdges)
    (x y : I × unitInterval) : P.edgeEval x = P.edgeEval y ↔ cyclicEdgeSetoid P.next x y := by
  constructor
  · intro he
    have hinj (i : I) : Function.Injective (AffineMap.lineMap (P.point i) (P.point (P.next i))) :=
      AffineMap.lineMap_injective ℝ (hp.1.ne (P.next_ne i).symm)
    by_cases hij : x.1 = y.1
    · have ht : x.2 = y.2 := by
        apply Subtype.ext
        apply hinj x.1
        simpa only [edgeEval, ← hij] using he
      have hxy : x = y := Prod.ext hij ht
      subst y
      rfl
    · have hx : P.edgeEval x ∈ segment ℝ (P.point x.1) (P.point (P.next x.1)) :=
        lineMap_mem_segment ℝ _ _ x.2.property
      have hy : P.edgeEval x ∈ segment ℝ (P.point y.1) (P.point (P.next y.1)) := by
        rw [he]
        exact lineMap_mem_segment ℝ _ _ y.2.property
      rcases hp.2 x.1 y.1 hij (P.edgeEval x) hx hy with ⟨hn,hz⟩ | ⟨hn,hz⟩
      · have hx1 : x.2 = 1 := by
          apply Subtype.ext
          apply hinj x.1
          simpa [edgeEval, hn] using hz
        have hy0 : y.2 = 0 := by
          apply Subtype.ext
          apply hinj y.1
          simpa [edgeEval] using he.symm.trans hz
        change edgeNormalize P.next x = edgeNormalize P.next y
        simp only [edgeNormalize, hx1, hy0, ite_true, zero_ne_one, ite_false, hn]
        exact Prod.ext rfl hy0.symm
      · have hx0 : x.2 = 0 := by
          apply Subtype.ext
          apply hinj x.1
          simpa [edgeEval] using hz
        have hy1 : y.2 = 1 := by
          apply Subtype.ext
          apply hinj y.1
          simpa [edgeEval, hn] using he.symm.trans hz
        change edgeNormalize P.next x = edgeNormalize P.next y
        simp only [edgeNormalize, hx0, hy1, ite_true, zero_ne_one, ite_false, hn]
        exact Prod.ext rfl hx0
  · exact P.edgeEval_compatible x y

theorem CyclicPolygon.realization_injective (P : CyclicPolygon I E) (hp : P.HasSimpleEdges) :
    Function.Injective P.realization := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact Quotient.sound ((P.edgeEval_eq_iff hp a b).mp h)

theorem CyclicPolygon.realization_range (P : CyclicPolygon I E) : range P.realization = P.trace := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine Quotient.inductionOn x ?_
    intro x
    exact ⟨x.1,lineMap_mem_segment ℝ _ _ x.2.property⟩
  · rintro ⟨i,hi⟩
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t,ht,he⟩ := hi
    exact ⟨Quotient.mk _ (i,⟨t,ht⟩),he⟩

variable [TopologicalSpace I] [DiscreteTopology I]

theorem CyclicPolygon.edgeEval_continuous (P : CyclicPolygon I E) : Continuous P.edgeEval := by
  unfold edgeEval
  simp only [AffineMap.lineMap_apply_module]
  have hp : Continuous P.point := continuous_of_discreteTopology
  have hn : Continuous (P.point ∘ P.next) := continuous_of_discreteTopology
  exact ((continuous_const.sub continuous_snd.subtype_val).smul (hp.comp continuous_fst)).add
    (continuous_snd.subtype_val.smul (hn.comp continuous_fst))

theorem CyclicPolygon.realization_continuous (P : CyclicPolygon I E) : Continuous P.realization :=
  P.edgeEval_continuous.quotient_lift P.edgeEval_compatible

/-- The finite nonintersection certificate now gives a genuine closed topological
embedding of the cyclic edge realization, with exactly the polygon's trace. -/
theorem CyclicPolygon.realization_isClosedEmbedding (P : CyclicPolygon I E)
    (hp : P.HasSimpleEdges) : IsClosedEmbedding P.realization :=
  P.realization_continuous.isClosedEmbedding (P.realization_injective hp)

theorem CyclicPolygon.general_position_isClosedEmbedding (P : CyclicPolygon I E)
    (hp : VertexGeneralPosition P.point) : IsClosedEmbedding P.realization :=
  P.realization_isClosedEmbedding (P.simple_edges_of_general_position hp)

theorem CyclicPolygon.delete_isClosedEmbedding {r : ℕ} (P : CyclicPolygon I E)
    (hp : VertexGeneralPosition P.point) (D : IndependentDeletion I r)
    (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I) (x : Cube r) :
    IsClosedEmbedding (P.delete D hnext hn x).realization :=
  (P.delete D hnext hn x).realization_isClosedEmbedding (P.delete_simple_edges hp D hnext hn x)

end
end KnotRemanence
