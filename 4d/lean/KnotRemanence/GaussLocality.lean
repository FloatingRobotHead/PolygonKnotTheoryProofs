module

public import KnotRemanence.ArrowSupport
public import Mathlib.Data.Finset.Union

/-!
From a bounded subdiagram formula to deletion-local crossing jumps.
All endpoint-order comparisons are included explicitly. This proves the finite
combinatorial implication; it does not prove GPV or realizability by geometric knots.
-/

@[expose] public section

namespace KnotRemanence

noncomputable section

variable {A G : Type*} [DecidableEq A] [AddCommGroup G]

structure DiagramData (A : Type*) where
  present : A → Bool
  sign : A → Bool
  direction : A → Bool
  before : (A × Bool) → (A × Bool) → Bool

@[ext] structure SelectedData (s : Finset A) where
  sign : s → Bool
  direction : s → Bool
  before : (s × Bool) → (s × Bool) → Bool

def selectData (D : DiagramData A) (s : Finset A) : SelectedData s where
  sign := fun a => D.sign a
  direction := fun a => D.direction a
  before := fun a b => D.before (a.1, a.2) (b.1, b.2)

def diagramTerm (w : ∀ s : Finset A, SelectedData s → G)
    (D : DiagramData A) (s : Finset A) : G :=
  if ∀ a ∈ s, D.present a = true then w s (selectData D s) else 0

omit [DecidableEq A] in
theorem diagramTerm_eq_of_agreement
    (w : ∀ s : Finset A, SelectedData s → G) (D E : DiagramData A) (s : Finset A)
    (hp : ∀ a ∈ s, D.present a = E.present a)
    (hs : ∀ a ∈ s, D.sign a = E.sign a)
    (hd : ∀ a ∈ s, D.direction a = E.direction a)
    (ho : ∀ a ∈ s, ∀ b ∈ s, ∀ e f, D.before (a,e) (b,f) = E.before (a,e) (b,f)) :
    diagramTerm w D s = diagramTerm w E s := by
  have hactive : (∀ a ∈ s, D.present a = true) ↔ (∀ a ∈ s, E.present a = true) := by
    constructor
    · intro h a ha
      rw [← hp a ha]
      exact h a ha
    · intro h a ha
      rw [hp a ha]
      exact h a ha
  have hdata : selectData D s = selectData E s := by
    apply SelectedData.ext
    · funext a
      exact hs a a.property
    · funext a
      exact hd a a.property
    · funext a b
      exact ho a.1 a.1.property b.1 b.1.property a.2 b.2
  simp only [diagramTerm, hactive, hdata]

structure LocalDiagramFamily {r : ℕ} (support : A → Finset (Fin r)) where
  diagram : Cube r → DiagramData A
  present_local : ∀ a, DependsOn (fun x => (diagram x).present a) (support a)
  sign_local : ∀ a, DependsOn (fun x => (diagram x).sign a) (support a)
  direction_local : ∀ a, DependsOn (fun x => (diagram x).direction a) (support a)
  order_local : ∀ a b e f,
    DependsOn (fun x => (diagram x).before (a,e) (b,f)) (support a ∪ support b)

omit [DecidableEq A] in
theorem diagramTerm_depends_on_union {r : ℕ} {support : A → Finset (Fin r)}
    (F : LocalDiagramFamily support) (w : ∀ s : Finset A, SelectedData s → G)
    (s : Finset A) : DependsOn (fun x => diagramTerm w (F.diagram x) s) (s.biUnion support) := by
  intro x y hxy
  have ha (a : A) (ha : a ∈ s) : ∀ j ∈ support a, x j = y j := by
    intro j hj
    exact hxy j (Finset.mem_biUnion.mpr ⟨a, ha, hj⟩)
  apply diagramTerm_eq_of_agreement
  · intro a h
    exact F.present_local a x y (ha a h)
  · intro a h
    exact F.sign_local a x y (ha a h)
  · intro a h
    exact F.direction_local a x y (ha a h)
  · intro a h₁ b h₂ e f
    apply F.order_local a b e f x y
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact ha a h₁ j hj
    · exact ha b h₂ j hj

theorem biUnion_card_le_twice {r : ℕ} (support : A → Finset (Fin r))
    (h : ∀ a, (support a).card ≤ 2) (s : Finset A) :
    (s.biUnion support).card ≤ 2 * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu := Finset.card_union_le (support a) (s.biUnion support)
    have hc := h a
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    omega

structure DiagramCrossing (r : ℕ) (A : Type*) [DecidableEq A] where
  support : A → Finset (Fin r)
  support_card : ∀ a, (support a).card ≤ 2
  marked : A
  marked_empty : support marked = ∅
  plus : LocalDiagramFamily support
  minus : LocalDiagramFamily support
  present_agree : ∀ x a, (plus.diagram x).present a = (minus.diagram x).present a
  sign_agree : ∀ x a, a ≠ marked → (plus.diagram x).sign a = (minus.diagram x).sign a
  direction_agree : ∀ x a, a ≠ marked →
    (plus.diagram x).direction a = (minus.diagram x).direction a
  order_agree : ∀ x a b e f,
    (plus.diagram x).before (a,e) (b,f) = (minus.diagram x).before (a,e) (b,f)

theorem term_agrees_without_marked {r : ℕ} (C : DiagramCrossing r A)
    (w : ∀ s : Finset A, SelectedData s → G) (s : Finset A) (h : C.marked ∉ s)
    (x : Cube r) : diagramTerm w (C.plus.diagram x) s = diagramTerm w (C.minus.diagram x) s := by
  apply diagramTerm_eq_of_agreement
  · intro a _
    exact C.present_agree x a
  · intro a ha
    exact C.sign_agree x a (by intro he; exact h (he ▸ ha))
  · intro a ha
    exact C.direction_agree x a (by intro he; exact h (he ▸ ha))
  · intro a _ b _ e f
    exact C.order_agree x a b e f

theorem erase_marked_support {r : ℕ} (C : DiagramCrossing r A) (s : Finset A)
    (h : C.marked ∈ s) : s.biUnion C.support = (s.erase C.marked).biUnion C.support := by
  calc
    s.biUnion C.support = (insert C.marked (s.erase C.marked)).biUnion C.support := by
      rw [Finset.insert_erase h]
    _ = (s.erase C.marked).biUnion C.support := by
      rw [Finset.biUnion_insert, C.marked_empty, Finset.empty_union]

def diagramJumpTerm {r d : ℕ} (C : DiagramCrossing r A)
    (w : ∀ s : Finset A, SelectedData s → G) (s : Finset A)
    (hsize : s.card ≤ d) : LocalTerm r (2*d-2) G where
  eval := fun x => diagramTerm w (C.plus.diagram x) s - diagramTerm w (C.minus.diagram x) s
  support := if C.marked ∈ s then (s.erase C.marked).biUnion C.support else ∅
  card_le := by
    split_ifs with hm
    · have hc := biUnion_card_le_twice C.support C.support_card (s.erase C.marked)
      have he := Finset.card_erase_of_mem hm
      have hp := Finset.card_pos.mpr ⟨C.marked, hm⟩
      omega
    · simp
  depends := by
    split_ifs with hm
    · have hp := diagramTerm_depends_on_union C.plus w s
      have hn := diagramTerm_depends_on_union C.minus w s
      rw [erase_marked_support C s hm] at hp hn
      intro x y hxy
      exact congrArg₂ (· - ·) (hp x y hxy) (hn x y hxy)
    · intro x y _
      dsimp only
      rw [term_agrees_without_marked C w s hm x, term_agrees_without_marked C w s hm y]
      simp

def gaussValue (w : ∀ s : Finset A, SelectedData s → G)
    (selections : List (Finset A)) (D : DiagramData A) : G :=
  (selections.map (diagramTerm w D)).sum

theorem list_sum_sub {T : Type*} (l : List T) (f g : T → G) :
    (l.map f).sum - (l.map g).sum = (l.map (fun t => f t - g t)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show f t + (l.map f).sum - (g t + (l.map g).sum) =
      (f t - g t) + ((l.map f).sum - (l.map g).sum) by abel, ih]

/-- A bounded subdiagram formula really supplies the local-term expansion.
No finite-type-to-GPV existence claim is hidden in this theorem. -/
theorem gauss_jump_has_local_expansion {r d : ℕ} (C : DiagramCrossing r A)
    (w : ∀ s : Finset A, SelectedData s → G) (selections : List (Finset A))
    (hsize : ∀ s ∈ selections, s.card ≤ d) :
    ∃ terms : List (LocalTerm r (2*d-2) G), ∀ x,
      gaussValue w selections (C.plus.diagram x) - gaussValue w selections (C.minus.diagram x) =
        (terms.map (fun t => t.eval x)).sum := by
  refine ⟨selections.attach.map (fun s => diagramJumpTerm C w s.val (hsize s.val s.property)), ?_⟩
  intro x
  simp only [gaussValue, list_sum_sub, List.map_map, Function.comp_def, diagramJumpTerm]
  exact congrArg List.sum (List.attach_map_val (l := selections)
    (f := fun s => diagramTerm w (C.plus.diagram x) s - diagramTerm w (C.minus.diagram x) s)).symm

theorem gauss_jump_cancels {r d : ℕ} (C : DiagramCrossing r A)
    (w : ∀ s : Finset A, SelectedData s → G) (selections : List (Finset A))
    (hsize : ∀ s ∈ selections, s.card ≤ d) (hr : 2*d-2 < r) :
    altSum r (fun x => gaussValue w selections (C.plus.diagram x) -
      gaussValue w selections (C.minus.diagram x)) = 0 := by
  obtain ⟨terms, ht⟩ := gauss_jump_has_local_expansion C w selections hsize
  have heq : (fun x => gaussValue w selections (C.plus.diagram x) -
      gaussValue w selections (C.minus.diagram x)) =
      (fun x => ((terms.map (fun t => t.eval)).map (fun f => f x)).sum) := by
    funext x
    simpa [List.map_map, Function.comp_def] using ht x
  rw [heq]
  apply altSum_eq_zero_of_local_terms
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
  exact ⟨t.support, lt_of_le_of_lt t.card_le hr, t.depends⟩

/-- Concrete diagram data for a deletion event. The geometry must supply these
families, their sizes and their bounded Gauss formula; the local expansion is derived. -/
structure GaussDeletionData {P : Type*} (size : P → ℕ) (v : P → G)
    (n d : ℕ) (p q : P) (A : Type*) [DecidableEq A] where
  leftLength : ℕ
  rightLength : ℕ
  size_count : leftLength + rightLength + 4 = n
  r : ℕ
  r_eq : r = (leftLength + 1) / 2 + (rightLength + 1) / 2
  plus : Cube r → P
  minus : Cube r → P
  plus_origin : plus (zeroCube r) = p
  minus_origin : minus (zeroCube r) = q
  smaller : ∀ x, x ≠ zeroCube r → size (plus x) < n ∧ size (minus x) < n
  diagrams : DiagramCrossing r A
  weight : ∀ s : Finset A, SelectedData s → G
  selections : List (Finset A)
  bounded : ∀ s ∈ selections, s.card ≤ d
  plus_formula : ∀ x, v (plus x) = gaussValue weight selections (diagrams.plus.diagram x)
  minus_formula : ∀ x, v (minus x) = gaussValue weight selections (diagrams.minus.diagram x)

def GaussDeletionData.toDeletionCrossing {P : Type*} {size : P → ℕ} {v : P → G}
    {n d : ℕ} {p q : P} (data : GaussDeletionData size v n d p q A) :
    DeletionCrossing size v n d p q where
  leftLength := data.leftLength
  rightLength := data.rightLength
  size_count := data.size_count
  r := data.r
  r_eq := data.r_eq
  plus := data.plus
  minus := data.minus
  plus_origin := data.plus_origin
  minus_origin := data.minus_origin
  smaller := data.smaller
  terms := Classical.choose (gauss_jump_has_local_expansion data.diagrams data.weight
    data.selections data.bounded)
  expansion := by
    intro x
    rw [data.plus_formula, data.minus_formula]
    exact Classical.choose_spec (gauss_jump_has_local_expansion data.diagrams data.weight
      data.selections data.bounded) x

theorem crossing_preserves_value_from_gauss {P : Type*} {size : P → ℕ} {v : P → G}
    {n d : ℕ} {p q : P} (hd : 1 ≤ d) (hn : 4*d < n)
    (data : GaussDeletionData size v n d p q A)
    (hsmall : ∀ z, size z < n → v z = 0) : v p = v q :=
  crossing_preserves_value hd hn data.toDeletionCrossing hsmall

end

end KnotRemanence
