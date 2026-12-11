module

public import KnotRemanence.CyclicDeletion
public import KnotRemanence.Geometry

/-!
Cyclic polygons have actual points and straight edges. The definition permits
self-intersections: embeddedness is a separate obligation, not hidden in a name.
Independent deletion constructs a new polygon, preserves the source points and
cyclic traversal, and realizes precisely the controlled candidate-segment pool.
-/

@[expose] public section

namespace KnotRemanence

noncomputable section

variable {I E T : Type*} [Fintype I] {r : ℕ}

structure CyclicPolygon (I E : Type*) [Fintype I] where
  point : I → E
  next : I ≃ I
  connected : ∀ i j, ∃ n, (next : I → I)^[n] i = j
  at_least_three : 3 ≤ Fintype.card I

def CyclicPolygon.vertexCount (_P : CyclicPolygon I E) : ℕ := Fintype.card I

theorem IndependentDeletion.retained_card (D : IndependentDeletion I r) (x : Cube r) :
    Fintype.card (D.Retained x) = (D.vertices x).card :=
  Fintype.card_subtype (fun i => D.removed x i = false)

/-- When at least five vertices start, independence leaves a polygon with at
least three vertices, in the original cyclic traversal order. -/
def CyclicPolygon.delete (P : CyclicPolygon I E) (D : IndependentDeletion I r)
    (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I) (x : Cube r) :
    CyclicPolygon (D.Retained x) E where
  point i := P.point i.val
  next := D.retainedNext x
  connected := D.retainedNext_connected (by rw [hnext]; exact P.connected) x
  at_least_three := by
    rw [D.retained_card]
    exact D.three_vertices_remain hn x

theorem CyclicPolygon.delete_point (P : CyclicPolygon I E) (D : IndependentDeletion I r)
    (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I)
    (x : Cube r) (i : D.Retained x) :
    (P.delete D hnext hn x).point i = P.point i.val := rfl

/-- No point moves off the original fixed source curve. -/
theorem CyclicPolygon.delete_vertices_on_source (P : CyclicPolygon I E)
    (D : IndependentDeletion I r) (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I)
    (γ : T → E) (hsource : ∀ i, P.point i ∈ Set.range γ)
    (x : Cube r) (i : D.Retained x) :
    (P.delete D hnext hn x).point i ∈ Set.range γ := hsource i.val

theorem CyclicPolygon.delete_injective (P : CyclicPolygon I E)
    (D : IndependentDeletion I r) (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I)
    (hp : Function.Injective P.point) (x : Cube r) :
    Function.Injective (P.delete D hnext hn x).point :=
  hp.comp Subtype.coe_injective

theorem CyclicPolygon.delete_card_exact (P : CyclicPolygon I E)
    (D : IndependentDeletion I r) (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I)
    (x : Cube r) :
    (P.delete D hnext hn x).vertexCount +
      (Finset.univ.filter (fun j => x j = true)).card = P.vertexCount := by
  unfold CyclicPolygon.vertexCount
  rw [D.retained_card]
  exact D.vertices_card_exact x

theorem CyclicPolygon.delete_strictly_smaller (P : CyclicPolygon I E)
    (D : IndependentDeletion I r) (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I)
    (x : Cube r) (hx : x ≠ zeroCube r) :
    (P.delete D hnext hn x).vertexCount < P.vertexCount := by
  unfold CyclicPolygon.vertexCount
  rw [D.retained_card]
  exact D.vertices_strictly_smaller x hx

/-- A successor cycle with at least three vertices cannot have a two-step orbit. -/
theorem CyclicPolygon.next_next_ne (P : CyclicPolygon I E) (i : I) :
    P.next (P.next i) ≠ i := by
  classical
  intro htwo
  have horbit : ∀ n, (P.next : I → I)^[n] i = i ∨
      (P.next : I → I)^[n] i = P.next i := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr (congrArg P.next h)
      · exact Or.inl ((congrArg P.next h).trans htwo)
  have hsubset : (Finset.univ : Finset I) ⊆ {i, P.next i} := by
    intro j _
    obtain ⟨n, rfl⟩ := P.connected i j
    simpa only [Finset.mem_insert, Finset.mem_singleton] using horbit n
  have hc := Finset.card_le_card hsubset
  have hb : ({i, P.next i} : Finset I).card ≤ 2 := by
    calc
      _ ≤ ({P.next i} : Finset I).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have ht := P.at_least_three
  rw [Finset.card_univ] at hc
  omega

theorem CyclicPolygon.next_ne (P : CyclicPolygon I E) (i : I) : P.next i ≠ i := by
  intro h
  exact P.next_next_ne i (by rw [h, h])

variable [AddCommGroup E] [Module ℝ E]

/-- The geometric trace is the union of the polygon's closed straight edges. -/
def CyclicPolygon.trace (P : CyclicPolygon I E) : Set E :=
  {z | ∃ i, z ∈ segment ℝ (P.point i) (P.point (P.next i))}

/-- Exact geometric realization of the fixed candidate-edge activation model. -/
theorem CyclicPolygon.delete_trace_eq_candidates (P : CyclicPolygon I E)
    (D : IndependentDeletion I r) (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I)
    (x : Cube r) :
    (P.delete D hnext hn x).trace =
      {z | ∃ e : DeletionEdge I r, D.edgeActive e x = true ∧
        z ∈ segment ℝ (P.point (D.edgeStart e)) (P.point (D.edgeEnd e))} := by
  ext z
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨e, he, hs, ht⟩ := D.successor_has_active_edge x i.val i.property
    refine ⟨e, he, ?_⟩
    rw [hs, ht]
    exact hi
  · rintro ⟨e, he, hz⟩
    obtain ⟨hs, ht⟩ := D.active_edge_is_successor x e he
    refine ⟨⟨D.edgeStart e, hs⟩, ?_⟩
    change z ∈ segment ℝ (P.point (D.edgeStart e))
      (P.point (D.nextIndex x (D.edgeStart e)))
    rw [ht]
    exact hz

theorem CyclicPolygon.delete_zero_trace (P : CyclicPolygon I E)
    (D : IndependentDeletion I r) (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I) :
    (P.delete D hnext hn (zeroCube r)).trace = P.trace := by
  ext z
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.val, ?_⟩
    simpa [CyclicPolygon.delete, IndependentDeletion.retainedNext,
      IndependentDeletion.nextIndex, D.removed_zero, hnext] using hi
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, D.removed_zero i⟩, ?_⟩
    simpa [CyclicPolygon.delete, IndependentDeletion.retainedNext,
      IndependentDeletion.nextIndex, D.removed_zero, hnext] using hi

end

end KnotRemanence
