module

public import KnotRemanence.PolygonDeletion
public import Mathlib.Tactic.FinCases

/-!
Straight-edge intersection certificates for generic cyclic polygons and every
independent deletion state. This proves the finite segment-incidence conditions;
a topological embedding of the parameter circle and ambient isotopy are not
defined or proved here. GenericPolygons.lean later supplies generic tuples
on nonplanar globally analytic sources.
-/

@[expose] public section

namespace KnotRemanence

variable {I J E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite point conditions needed to exclude improper edge intersections. -/
structure VertexGeneralPosition (p : I → E) : Prop where
  injective : Function.Injective p
  triples : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (p ∘ q)
  quadruples : QuadrupleGeneralPosition p

theorem VertexGeneralPosition.restrict {p : I → E} (hp : VertexGeneralPosition p)
    (f : J → I) (hf : Function.Injective f) : VertexGeneralPosition (p ∘ f) where
  injective := hp.injective.comp hf
  triples q hq := hp.triples (f ∘ q) (hf.comp hq)
  quadruples q hq := hp.quadruples (f ∘ q) (hf.comp hq)

theorem three_indices_injective (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a,b,c] : Fin 3 → I) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem four_indices_injective (a b c d : I) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a,b,c,d] : Fin 4 → I) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

variable [Fintype I]

theorem CyclicPolygon.nonadjacent_edges_disjoint (P : CyclicPolygon I E)
    (hp : VertexGeneralPosition P.point) (i j : I) (hij : i ≠ j)
    (hni : P.next i ≠ j) (hnj : P.next j ≠ i) :
    Disjoint (segment ℝ (P.point i) (P.point (P.next i)))
      (segment ℝ (P.point j) (P.point (P.next j))) := by
  have hq := four_indices_injective i (P.next i) j (P.next j)
    (P.next_ne i).symm hij hnj.symm hni (P.next.injective.ne hij) (P.next_ne j).symm
  simpa using four_point_edges_disjoint (P.point ∘ ![i,P.next i,j,P.next j])
    (hp.quadruples _ hq)

theorem CyclicPolygon.adjacent_edges_intersection (P : CyclicPolygon I E)
    (hp : VertexGeneralPosition P.point) (i : I) :
    segment ℝ (P.point i) (P.point (P.next i)) ∩
      segment ℝ (P.point (P.next i)) (P.point (P.next (P.next i))) =
      {P.point (P.next i)} := by
  have hq := three_indices_injective i (P.next i) (P.next (P.next i))
    (P.next_ne i).symm (P.next_next_ne i).symm (P.next_ne (P.next i)).symm
  simpa using independent_adjacent_edges_intersection
    (P.point ∘ ![i,P.next i,P.next (P.next i)]) (hp.triples _ hq)
    (a := (0 : Fin 3)) (b := (1 : Fin 3)) (c := (2 : Fin 3)) (by decide)

/-- All vertices are distinct; different edges intersect only when consecutive,
and then only at their common endpoint. This is a segment-incidence certificate. -/
def CyclicPolygon.HasSimpleEdges (P : CyclicPolygon I E) : Prop :=
  Function.Injective P.point ∧
    ∀ i j, i ≠ j → ∀ z,
      z ∈ segment ℝ (P.point i) (P.point (P.next i)) →
      z ∈ segment ℝ (P.point j) (P.point (P.next j)) →
      (P.next i = j ∧ z = P.point j) ∨ (P.next j = i ∧ z = P.point i)

theorem CyclicPolygon.simple_edges_of_general_position (P : CyclicPolygon I E)
    (hp : VertexGeneralPosition P.point) : P.HasSimpleEdges := by
  refine ⟨hp.injective, ?_⟩
  intro i j hij z hi hj
  by_cases hni : P.next i = j
  · left
    refine ⟨hni, ?_⟩
    have hm : z ∈ segment ℝ (P.point i) (P.point (P.next i)) ∩
        segment ℝ (P.point (P.next i)) (P.point (P.next (P.next i))) :=
      ⟨hi, by simpa [hni] using hj⟩
    rw [P.adjacent_edges_intersection hp i] at hm
    simpa [hni] using hm
  by_cases hnj : P.next j = i
  · right
    refine ⟨hnj, ?_⟩
    have hm : z ∈ segment ℝ (P.point j) (P.point (P.next j)) ∩
        segment ℝ (P.point (P.next j)) (P.point (P.next (P.next j))) :=
      ⟨hj, by simpa [hnj] using hi⟩
    rw [P.adjacent_edges_intersection hp j] at hm
    simpa [hnj] using hm
  exact False.elim (Set.disjoint_left.mp
    (P.nonadjacent_edges_disjoint hp i j hij hni hnj) hi hj)

theorem CyclicPolygon.delete_general_position {r : ℕ} (P : CyclicPolygon I E)
    (hp : VertexGeneralPosition P.point) (D : IndependentDeletion I r)
    (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I) (x : Cube r) :
    VertexGeneralPosition (P.delete D hnext hn x).point :=
  hp.restrict Subtype.val Subtype.coe_injective

/-- All Boolean deletion states satisfy the geometric nonintersection certificate. -/
theorem CyclicPolygon.delete_simple_edges {r : ℕ} (P : CyclicPolygon I E)
    (hp : VertexGeneralPosition P.point) (D : IndependentDeletion I r)
    (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I) (x : Cube r) :
    (P.delete D hnext hn x).HasSimpleEdges :=
  (P.delete D hnext hn x).simple_edges_of_general_position
    (P.delete_general_position hp D hnext hn x)

end KnotRemanence
