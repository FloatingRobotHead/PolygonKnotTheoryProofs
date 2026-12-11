module

public import KnotRemanence.CandidateSegments
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate

/-!
Independent deletions in an actual finite successor cycle. Retained vertices
keep their original positions; the new successor skips exactly the deleted
neighbor. Candidate edges are the original edges and the selected shortcuts.
No ambient-isotopy or generic-path theorem is asserted here.
-/

@[expose] public section

namespace KnotRemanence

noncomputable section

variable {I E : Type*} {r : ℕ}

/-- Labels name the independently deletable vertices. Adjacent vertices cannot
both carry a deletion label. The equivalence prevents duplicate or unused labels. -/
structure IndependentDeletion (I : Type*) (r : ℕ) where
  next : I ≃ I
  chosen : Fin r → I
  label : I → Option (Fin r)
  label_iff : ∀ i j, label i = some j ↔ chosen j = i
  separated : ∀ i, label i = none ∨ label (next i) = none

def deletionLabel (chosen : Fin r ↪ I) (i : I) : Option (Fin r) := by
  classical
  exact if h : ∃ j, chosen j = i then some h.choose else none

theorem deletionLabel_iff (chosen : Fin r ↪ I) (i : I) (j : Fin r) :
    deletionLabel chosen i = some j ↔ chosen j = i := by
  classical
  unfold deletionLabel
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · intro heq
      exact heq ▸ h.choose_spec
    · intro hj
      exact chosen.injective (h.choose_spec.trans hj.symm)
  · rename_i h
    constructor
    · intro hf
      cases hf
    · intro hj
      exact False.elim (h ⟨j, hj⟩)

/-- Every finite independent selection supplies all the control data. -/
def independentDeletionOfEmbedding (next : I ≃ I) (chosen : Fin r ↪ I)
    (hsep : ∀ j k, next (chosen j) ≠ chosen k) : IndependentDeletion I r where
  next := next
  chosen := chosen
  label := deletionLabel chosen
  label_iff := deletionLabel_iff chosen
  separated := by
    intro i
    cases hi : deletionLabel chosen i with
    | none => exact Or.inl rfl
    | some j =>
      right
      cases hn : deletionLabel chosen (next i) with
      | none => rfl
      | some k =>
        have hj := (deletionLabel_iff chosen i j).mp hi
        have hk := (deletionLabel_iff chosen (next i) k).mp hn
        exact False.elim (hsep j k (by rw [hj, hk]))

def IndependentDeletion.removed (D : IndependentDeletion I r) (x : Cube r) (i : I) : Bool :=
  match D.label i with
  | none => false
  | some j => x j

theorem IndependentDeletion.label_chosen (D : IndependentDeletion I r) (j : Fin r) :
    D.label (D.chosen j) = some j := (D.label_iff _ _).mpr rfl

theorem IndependentDeletion.chosen_injective (D : IndependentDeletion I r) :
    Function.Injective D.chosen := by
  intro j k h
  have hj := D.label_chosen j
  rw [h, D.label_chosen k] at hj
  exact Option.some.inj hj.symm

theorem IndependentDeletion.removed_chosen (D : IndependentDeletion I r)
    (x : Cube r) (j : Fin r) : D.removed x (D.chosen j) = x j := by
  simp [IndependentDeletion.removed, D.label_chosen]

theorem IndependentDeletion.removed_zero (D : IndependentDeletion I r) (i : I) :
    D.removed (zeroCube r) i = false := by
  cases h : D.label i <;> simp [IndependentDeletion.removed, h, zeroCube]

theorem IndependentDeletion.next_not_removed (D : IndependentDeletion I r)
    (x : Cube r) (i : I) (hi : D.removed x i = true) :
    D.removed x (D.next i) = false := by
  rcases D.separated i with h | h
  · simp [IndependentDeletion.removed, h] at hi
  · simp [IndependentDeletion.removed, h]

theorem IndependentDeletion.prev_not_removed (D : IndependentDeletion I r)
    (x : Cube r) (i : I) (hi : D.removed x i = true) :
    D.removed x (D.next.symm i) = false := by
  rcases D.separated (D.next.symm i) with h | h
  · simp [IndependentDeletion.removed, h]
  · simp only [Equiv.apply_symm_apply] at h
    simp [IndependentDeletion.removed, h] at hi

/-- The successor in the retained polygon, written using original indices. -/
def IndependentDeletion.nextIndex (D : IndependentDeletion I r) (x : Cube r) (i : I) : I :=
  if D.removed x (D.next i) then D.next (D.next i) else D.next i

def IndependentDeletion.prevIndex (D : IndependentDeletion I r) (x : Cube r) (i : I) : I :=
  if D.removed x (D.next.symm i) then D.next.symm (D.next.symm i) else D.next.symm i

theorem IndependentDeletion.nextIndex_retained (D : IndependentDeletion I r)
    (x : Cube r) (i : I) : D.removed x (D.nextIndex x i) = false := by
  unfold IndependentDeletion.nextIndex
  split
  · exact D.next_not_removed x _ (by assumption)
  · simpa using (by assumption : ¬ D.removed x (D.next i) = true)

theorem IndependentDeletion.prevIndex_retained (D : IndependentDeletion I r)
    (x : Cube r) (i : I) : D.removed x (D.prevIndex x i) = false := by
  unfold IndependentDeletion.prevIndex
  split
  · exact D.prev_not_removed x _ (by assumption)
  · simpa using (by assumption : ¬ D.removed x (D.next.symm i) = true)

theorem IndependentDeletion.prevIndex_nextIndex (D : IndependentDeletion I r)
    (x : Cube r) (i : I) (hi : D.removed x i = false) :
    D.prevIndex x (D.nextIndex x i) = i := by
  by_cases hn : D.removed x (D.next i) = true
  · simp [IndependentDeletion.nextIndex, IndependentDeletion.prevIndex, hn]
  · simp [IndependentDeletion.nextIndex, IndependentDeletion.prevIndex, hn, hi]

theorem IndependentDeletion.nextIndex_prevIndex (D : IndependentDeletion I r)
    (x : Cube r) (i : I) (hi : D.removed x i = false) :
    D.nextIndex x (D.prevIndex x i) = i := by
  by_cases hn : D.removed x (D.next.symm i) = true
  · simp [IndependentDeletion.nextIndex, IndependentDeletion.prevIndex, hn]
  · simp [IndependentDeletion.nextIndex, IndependentDeletion.prevIndex, hn, hi]

abbrev IndependentDeletion.Retained (D : IndependentDeletion I r) (x : Cube r) :=
  {i : I // D.removed x i = false}

/-- This is a genuine permutation of the retained vertices, not an assumed map. -/
def IndependentDeletion.retainedNext (D : IndependentDeletion I r) (x : Cube r) :
    D.Retained x ≃ D.Retained x where
  toFun i := ⟨D.nextIndex x i, D.nextIndex_retained x i⟩
  invFun i := ⟨D.prevIndex x i, D.prevIndex_retained x i⟩
  left_inv i := Subtype.ext (D.prevIndex_nextIndex x i i.property)
  right_inv i := Subtype.ext (D.nextIndex_prevIndex x i i.property)

/-- Project an original index to the first retained vertex at or after it. -/
def IndependentDeletion.projectIndex (D : IndependentDeletion I r) (x : Cube r) (i : I) : I :=
  if D.removed x i then D.next i else i

theorem IndependentDeletion.projectIndex_next (D : IndependentDeletion I r)
    (x : Cube r) (i : I) :
    D.projectIndex x (D.next i) =
      if D.removed x i then D.projectIndex x i
      else D.nextIndex x (D.projectIndex x i) := by
  cases hi : D.removed x i with
  | false => simp [IndependentDeletion.projectIndex, IndependentDeletion.nextIndex, hi]
  | true =>
    have hn := D.next_not_removed x i hi
    simp [IndependentDeletion.projectIndex, hi, hn]

theorem IndependentDeletion.projected_orbit (D : IndependentDeletion I r)
    (x : Cube r) (i : I) (hi : D.removed x i = false) (n : ℕ) :
    ∃ k, (D.nextIndex x)^[k] i = D.projectIndex x ((D.next : I → I)^[n] i) := by
  induction n with
  | zero => exact ⟨0, by simp [IndependentDeletion.projectIndex, hi]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    rw [Function.iterate_succ_apply', D.projectIndex_next]
    cases h : D.removed x ((D.next : I → I)^[n] i) with
    | true => exact ⟨k, by simpa [h] using hk⟩
    | false =>
      exact ⟨k + 1, by simp [Function.iterate_succ_apply', hk]⟩

theorem IndependentDeletion.retainedNext_iterate_val (D : IndependentDeletion I r)
    (x : Cube r) (i : D.Retained x) (k : ℕ) :
    (((D.retainedNext x : D.Retained x → D.Retained x)^[k]) i).val =
      (D.nextIndex x)^[k] i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact congrArg (D.nextIndex x) ih

/-- If the original successor is one cycle, deletion cannot split it into cycles. -/
theorem IndependentDeletion.retainedNext_connected (D : IndependentDeletion I r)
    (hcycle : ∀ i j, ∃ n, (D.next : I → I)^[n] i = j)
    (x : Cube r) (i j : D.Retained x) :
    ∃ k, (D.retainedNext x : D.Retained x → D.Retained x)^[k] i = j := by
  obtain ⟨n, hn⟩ := hcycle i.val j.val
  obtain ⟨k, hk⟩ := D.projected_orbit x i.val i.property n
  refine ⟨k, Subtype.ext ?_⟩
  rw [D.retainedNext_iterate_val, hk, hn]
  simp [IndependentDeletion.projectIndex, j.property]

def IndependentDeletion.vertices (D : IndependentDeletion I r) [Fintype I]
    (x : Cube r) : Finset I := Finset.univ.filter (fun i => D.removed x i = false)

theorem IndependentDeletion.vertices_zero (D : IndependentDeletion I r) [Fintype I] :
    D.vertices (zeroCube r) = Finset.univ := by
  simp [IndependentDeletion.vertices, D.removed_zero]

theorem IndependentDeletion.removed_vertices_image (D : IndependentDeletion I r)
    [Fintype I] [DecidableEq I] (x : Cube r) :
    Finset.univ.filter (fun i => D.removed x i = true) =
      (Finset.univ.filter (fun j => x j = true)).image D.chosen := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hi
    cases hl : D.label i with
    | none => simp [IndependentDeletion.removed, hl] at hi
    | some j =>
      exact ⟨j, by simpa [IndependentDeletion.removed, hl] using hi,
        (D.label_iff i j).mp hl⟩
  · rintro ⟨j, hj, rfl⟩
    exact (D.removed_chosen x j).trans hj

/-- The vertex loss is exactly the number of activated deletion choices. -/
theorem IndependentDeletion.vertices_card_exact (D : IndependentDeletion I r)
    [Fintype I] (x : Cube r) :
    (D.vertices x).card + (Finset.univ.filter (fun j => x j = true)).card =
      Fintype.card I := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i => D.removed x i = false)
  simp only [Bool.not_eq_false, Finset.card_univ] at h
  rw [D.removed_vertices_image, Finset.card_image_of_injective _ D.chosen_injective] at h
  exact h

/-- A removed vertex has a distinct retained successor, so at least half remain. -/
theorem IndependentDeletion.at_least_half_remain (D : IndependentDeletion I r)
    [Fintype I] (x : Cube r) : Fintype.card I ≤ 2 * (D.vertices x).card := by
  classical
  let deleted := Finset.univ.filter (fun i => D.removed x i = true)
  have hsubset : deleted.image D.next ⊆ D.vertices x := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      D.next_not_removed x j (Finset.mem_filter.mp hj).2⟩
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ D.next.injective] at hc
  have htotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i => D.removed x i = false)
  simp only [Bool.not_eq_false, Finset.card_univ] at htotal
  change (D.vertices x).card + deleted.card = Fintype.card I at htotal
  omega

theorem IndependentDeletion.three_vertices_remain (D : IndependentDeletion I r)
    [Fintype I] (hn : 5 ≤ Fintype.card I) (x : Cube r) : 3 ≤ (D.vertices x).card := by
  have h := D.at_least_half_remain x
  omega

theorem IndependentDeletion.vertices_strictly_smaller (D : IndependentDeletion I r)
    [Fintype I] (x : Cube r) (hx : x ≠ zeroCube r) :
    (D.vertices x).card < Fintype.card I := by
  classical
  have hj : ∃ j, x j = true := by
    by_contra h
    apply hx
    funext j
    have h' : x j ≠ true := fun ht => h ⟨j, ht⟩
    simpa [zeroCube] using h'
  obtain ⟨j, hj⟩ := hj
  have hnot : D.chosen j ∉ D.vertices x := by
    simp [IndependentDeletion.vertices, D.removed_chosen, hj]
  have hss : D.vertices x ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by
      intro heq
      exact hnot (heq.symm ▸ Finset.mem_univ _)⟩
  simpa using Finset.card_lt_card hss

/-- Original edges, together with one shortcut for each deletable vertex. -/
abbrev DeletionEdge (I : Type*) (r : ℕ) := I ⊕ Fin r

def IndependentDeletion.edgeControl (D : IndependentDeletion I r) :
    DeletionEdge I r → Option (Fin r)
  | .inl i => (D.label i).orElse (fun _ => D.label (D.next i))
  | .inr j => some j

def deletionEdgeRequired : DeletionEdge I r → Bool
  | .inl _ => false
  | .inr _ => true

def IndependentDeletion.edgeStart (D : IndependentDeletion I r) : DeletionEdge I r → I
  | .inl i => i
  | .inr j => D.next.symm (D.chosen j)

def IndependentDeletion.edgeEnd (D : IndependentDeletion I r) : DeletionEdge I r → I
  | .inl i => D.next i
  | .inr j => D.next (D.chosen j)

def IndependentDeletion.edgeActive (D : IndependentDeletion I r)
    (e : DeletionEdge I r) (x : Cube r) : Bool :=
  segmentActive (D.edgeControl e) (deletionEdgeRequired e) x

theorem IndependentDeletion.original_active_iff (D : IndependentDeletion I r)
    (x : Cube r) (i : I) :
    D.edgeActive (.inl i) x = true ↔
      D.removed x i = false ∧ D.removed x (D.next i) = false := by
  rcases D.separated i with h | h
  · cases hn : D.label (D.next i) <;>
      simp [IndependentDeletion.edgeActive, IndependentDeletion.edgeControl,
        deletionEdgeRequired, segmentActive, IndependentDeletion.removed, h, hn]
  · cases hi : D.label i <;>
      simp [IndependentDeletion.edgeActive, IndependentDeletion.edgeControl,
        deletionEdgeRequired, segmentActive, IndependentDeletion.removed, h, hi]

theorem IndependentDeletion.shortcut_active_iff (D : IndependentDeletion I r)
    (x : Cube r) (j : Fin r) : D.edgeActive (.inr j) x = true ↔ x j = true := by
  simp [IndependentDeletion.edgeActive, IndependentDeletion.edgeControl,
    deletionEdgeRequired, segmentActive]

/-- Each active candidate is exactly a successor edge of the retained polygon. -/
theorem IndependentDeletion.active_edge_is_successor (D : IndependentDeletion I r)
    (x : Cube r) (e : DeletionEdge I r) (he : D.edgeActive e x = true) :
    D.removed x (D.edgeStart e) = false ∧
      D.nextIndex x (D.edgeStart e) = D.edgeEnd e := by
  cases e with
  | inl i =>
    obtain ⟨hi, hn⟩ := (D.original_active_iff x i).mp he
    exact ⟨hi, by simp [IndependentDeletion.edgeStart, IndependentDeletion.edgeEnd,
      IndependentDeletion.nextIndex, hn]⟩
  | inr j =>
    have hj := (D.shortcut_active_iff x j).mp he
    have hr : D.removed x (D.chosen j) = true := (D.removed_chosen x j).trans hj
    exact ⟨D.prev_not_removed x _ hr, by
      simp [IndependentDeletion.edgeStart, IndependentDeletion.edgeEnd,
        IndependentDeletion.nextIndex, hr]⟩

/-- Conversely, every retained successor edge occurs in the fixed candidate pool. -/
theorem IndependentDeletion.successor_has_active_edge (D : IndependentDeletion I r)
    (x : Cube r) (i : I) (hi : D.removed x i = false) :
    ∃ e : DeletionEdge I r, D.edgeActive e x = true ∧
      D.edgeStart e = i ∧ D.edgeEnd e = D.nextIndex x i := by
  cases hl : D.label (D.next i) with
  | none =>
    have hn : D.removed x (D.next i) = false := by
      simp [IndependentDeletion.removed, hl]
    exact ⟨.inl i, (D.original_active_iff x i).mpr ⟨hi, hn⟩, rfl, by
      simp [IndependentDeletion.edgeEnd, IndependentDeletion.nextIndex, hn]⟩
  | some j =>
    have hc : D.chosen j = D.next i := (D.label_iff _ _).mp hl
    have hn : D.removed x (D.next i) = x j := by simp [IndependentDeletion.removed, hl]
    cases hj : x j with
    | false =>
      exact ⟨.inl i, (D.original_active_iff x i).mpr ⟨hi, hn.trans hj⟩, rfl, by
        simp [IndependentDeletion.edgeEnd, IndependentDeletion.nextIndex, hn, hj]⟩
    | true =>
      exact ⟨.inr j, (D.shortcut_active_iff x j).mpr hj, by
        simp [IndependentDeletion.edgeStart, hc], by
        simp [IndependentDeletion.edgeEnd, IndependentDeletion.nextIndex, hc, hn, hj]⟩

/-- A crossing is indexed by its two candidate segments. -/
def IndependentDeletion.candidatePool (D : IndependentDeletion I r) :
    CandidatePool r (DeletionEdge I r) (DeletionEdge I r × DeletionEdge I r) where
  control := D.edgeControl
  required := deletionEdgeRequired
  left := Prod.fst
  right := Prod.snd

theorem IndependentDeletion.crossing_activation_local (D : IndependentDeletion I r)
    (a : DeletionEdge I r × DeletionEdge I r) :
    DependsOn (D.candidatePool.active a) (D.candidatePool.support a) ∧
      (D.candidatePool.support a).card ≤ 2 :=
  ⟨D.candidatePool.active_local a, D.candidatePool.support_card a⟩

/-- An original edge whose endpoints are protected has no deletion control. -/
theorem IndependentDeletion.protected_edge_control (D : IndependentDeletion I r)
    (i : I) (hi : D.label i = none) (hn : D.label (D.next i) = none) :
    D.edgeControl (.inl i) = none := by
  simp [IndependentDeletion.edgeControl, hi, hn]

/-- Protecting the four crossing endpoints removes every deletion variable
from the distinguished crossing's support. -/
theorem IndependentDeletion.protected_crossing_support (D : IndependentDeletion I r)
    (i j : I) (hi : D.label i = none) (hni : D.label (D.next i) = none)
    (hj : D.label j = none) (hnj : D.label (D.next j) = none) :
    D.candidatePool.support (.inl i, .inl j) = ∅ := by
  change controlSupport (D.edgeControl (.inl i)) ∪
    controlSupport (D.edgeControl (.inl j)) = ∅
  rw [D.protected_edge_control i hi hni, D.protected_edge_control j hj hnj]
  simp [controlSupport]

end

end KnotRemanence
