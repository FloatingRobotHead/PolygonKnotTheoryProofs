module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic

/-!
Actual affine geometry used in the polygon general-position argument.
These lemmas concern straight segments, not an abstract value map.
No generic-path or isotopy existence theorem is asserted here.
-/

@[expose] public section

namespace KnotRemanence

variable {E I : Type*} [AddCommGroup E] [Module ℝ E]

theorem segment_subset_span_image (p : I → E) (s : Set I) {i j : I}
    (hi : i ∈ s) (hj : j ∈ s) :
    segment ℝ (p i) (p j) ⊆ (affineSpan ℝ (p '' s) : Set E) :=
  (affineSpan ℝ (p '' s)).convex.segment_subset
    (mem_affineSpan ℝ ⟨i, hi, rfl⟩) (mem_affineSpan ℝ ⟨j, hj, rfl⟩)

theorem independent_segments_disjoint (p : I → E) (hp : AffineIndependent ℝ p)
    (s t : Set I) (hst : Disjoint s t) {a b c d : I}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ t) (hd : d ∈ t) :
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d)) :=
  (hp.affineSpan_disjoint_of_disjoint hst).mono
    (segment_subset_span_image p s ha hb) (segment_subset_span_image p t hc hd)

theorem four_point_edges_disjoint (p : Fin 4 → E) (hp : AffineIndependent ℝ p) :
    Disjoint (segment ℝ (p 0) (p 1)) (segment ℝ (p 2) (p 3)) := by
  apply independent_segments_disjoint p hp ({0,1} : Set (Fin 4)) ({2,3} : Set (Fin 4))
  · rw [Set.disjoint_left]
    intro i hi hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> simp at hj
  all_goals simp

/-- Intersecting edges with four endpoints cannot be affinely independent. -/
theorem crossing_forces_affine_dependence (p : Fin 4 → E) (z : E)
    (hab : z ∈ segment ℝ (p 0) (p 1)) (hcd : z ∈ segment ℝ (p 2) (p 3)) :
    ¬ AffineIndependent ℝ p := by
  intro hp
  exact Set.disjoint_left.mp (four_point_edges_disjoint p hp) hab hcd

theorem three_point_vertex_avoids_edge (p : Fin 3 → E) (hp : AffineIndependent ℝ p) :
    p 0 ∉ segment ℝ (p 1) (p 2) := by
  intro h
  have hspan := segment_subset_span_image p ({1,2} : Set (Fin 3))
    (by simp : (1 : Fin 3) ∈ ({1,2} : Set (Fin 3)))
    (by simp : (2 : Fin 3) ∈ ({1,2} : Set (Fin 3))) h
  have hzero := (hp.mem_affineSpan_iff 0 ({1,2} : Set (Fin 3))).mp hspan
  simp at hzero

/-- The four-point part of generic position for a possibly much larger polygon. -/
def QuadrupleGeneralPosition (p : I → E) : Prop :=
  ∀ q : Fin 4 → I, Function.Injective q → AffineIndependent ℝ (p ∘ q)

theorem generic_edges_disjoint (p : I → E) (hp : QuadrupleGeneralPosition p)
    (q : Fin 4 → I) (hq : Function.Injective q) :
    Disjoint (segment ℝ (p (q 0)) (p (q 1)))
      (segment ℝ (p (q 2)) (p (q 3))) :=
  four_point_edges_disjoint (p ∘ q) (hp q hq)

/-- Two consecutive independent edges meet only at their common endpoint. -/
theorem independent_adjacent_edges_meet_only_at (p : I → E)
    (hp : AffineIndependent ℝ p) {a b c : I} (hac : a ≠ c) {z : E}
    (hz₁ : z ∈ segment ℝ (p a) (p b)) (hz₂ : z ∈ segment ℝ (p b) (p c)) :
    z = p b := by
  have hset : ({a,b} : Set I) ∩ {b,c} = {b} := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hi, hj⟩
      rcases hi with rfl | hi
      · rcases hj with hj | hj
        · exact hj
        · exact False.elim (hac hj)
      · exact hi
    · intro hi
      exact ⟨Or.inr hi, Or.inl hi⟩
  have hz : z ∈ affineSpan ℝ (p '' ({a,b} : Set I)) ⊓
      affineSpan ℝ (p '' ({b,c} : Set I)) :=
    ⟨segment_subset_span_image p _ (by simp) (by simp) hz₁,
      segment_subset_span_image p _ (by simp) (by simp) hz₂⟩
  rw [hp.inf_affineSpan_eq_affineSpan_inter, hset, Set.image_singleton] at hz
  exact (AffineSubspace.mem_affineSpan_singleton ℝ E).mp hz

theorem independent_adjacent_edges_intersection (p : I → E)
    (hp : AffineIndependent ℝ p) {a b c : I} (hac : a ≠ c) :
    segment ℝ (p a) (p b) ∩ segment ℝ (p b) (p c) = {p b} := by
  ext z
  constructor
  · intro hz
    exact independent_adjacent_edges_meet_only_at p hp hac hz.1 hz.2
  · intro hz
    have heq : z = p b := hz
    subst z
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

end KnotRemanence
