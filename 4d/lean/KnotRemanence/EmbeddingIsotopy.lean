module

public import KnotRemanence.PolygonEmbedding
public import Mathlib.Topology.CompactOpen

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

/-- An isotopy through embeddings. Ambient extension is a separate theorem. -/
structure EmbeddingIsotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : X → Y) where
  map : unitInterval → X → Y
  continuous : Continuous (fun z : unitInterval × X => map z.1 z.2)
  source : map 0 = f
  target : map 1 = g
  embedding : ∀ t, IsEmbedding (map t)

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def CyclicPolygon.withPoints (P : CyclicPolygon I E) (p : I → E) : CyclicPolygon I E where
  point := p
  next := P.next
  connected := P.connected
  at_least_three := P.at_least_three

variable [TopologicalSpace I] [DiscreteTopology I]

omit [Fintype I] [NormedSpace ℝ E] in
theorem continuous_parameter_eval {T : Type*} [TopologicalSpace T]
    (p : T → I → E) (hp : ∀ i, Continuous (fun t => p t i)) :
    Continuous (fun z : T × I => p z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hi : {y : T × I | y.2 = z.2} ∈ 𝓝 z :=
    ((isOpen_discrete ({z.2} : Set I)).preimage continuous_snd).mem_nhds rfl
  apply ((hp z.2).continuousAt.comp continuousAt_fst).congr_of_eventuallyEq
  filter_upwards [hi] with y hy
  exact congrArg (p y.1) hy

/-- Joint continuity survives gluing the edge endpoints, with time as an
additional parameter. This proves a continuous family of embedded polygons. -/
theorem CyclicPolygon.realization_family_continuous (P : CyclicPolygon I E)
    (p : unitInterval → I → E) (hp : ∀ i, Continuous (fun t => p t i)) :
    Continuous (fun z : unitInterval × CyclicEdgeDomain P.next =>
      (P.withPoints (p z.1)).realization z.2) := by
  apply (isQuotientMap_quotient_mk' (s := cyclicEdgeSetoid P.next)).continuous_lift_prod_right
  change Continuous (fun z : unitInterval × (I × unitInterval) =>
    (P.withPoints (p z.1)).edgeEval z.2)
  simp only [CyclicPolygon.edgeEval, CyclicPolygon.withPoints, AffineMap.lineMap_apply_module]
  have h0 : Continuous (fun z : unitInterval × (I × unitInterval) => p z.1 z.2.1) :=
    (continuous_parameter_eval p hp).comp (continuous_fst.prodMk continuous_snd.fst)
  have h1 : Continuous (fun z : unitInterval × (I × unitInterval) => p z.1 (P.next z.2.1)) :=
    (continuous_parameter_eval (fun t i => p t (P.next i)) (fun i => hp (P.next i))).comp
      (continuous_fst.prodMk continuous_snd.fst)
  exact ((continuous_const.sub continuous_snd.snd.subtype_val).smul h0).add
    (continuous_snd.snd.subtype_val.smul h1)

def CyclicPolygon.embeddingIsotopy (P : CyclicPolygon I E)
    (p : unitInterval → I → E) (hp : ∀ i, Continuous (fun t => p t i))
    (hs : ∀ t, (P.withPoints (p t)).HasSimpleEdges) :
    EmbeddingIsotopy (P.withPoints (p 0)).realization (P.withPoints (p 1)).realization where
  map t := (P.withPoints (p t)).realization
  continuous := P.realization_family_continuous p hp
  source := rfl
  target := rfl
  embedding t := ((P.withPoints (p t)).realization_isClosedEmbedding (hs t)).isEmbedding

theorem CyclicPolygon.general_position_embeddingIsotopy (P : CyclicPolygon I E)
    (p : unitInterval → I → E) (hp : ∀ i, Continuous (fun t => p t i))
    (hg : ∀ t, VertexGeneralPosition (p t)) :
    Nonempty (EmbeddingIsotopy (P.withPoints (p 0)).realization (P.withPoints (p 1)).realization) :=
  ⟨P.embeddingIsotopy p hp (fun t => (P.withPoints (p t)).simple_edges_of_general_position (hg t))⟩

end
end KnotRemanence
