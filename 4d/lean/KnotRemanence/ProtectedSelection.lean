module

public import KnotRemanence.PolygonSimplicity
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Construct the independent deletion choices on the actual numbered cycle.
The protected edges are (0,1) and (a+2,a+3); the two residual paths have
lengths a and b. The selection works also when either path is empty. -/

@[expose] public section
namespace KnotRemanence
noncomputable section

def deletionCount (a b : ℕ) : ℕ := (a + 1) / 2 + (b + 1) / 2

def selectedIndex (a b : ℕ) (j : Fin (deletionCount a b)) : Fin (a + b + 4) :=
  ⟨if j.val < (a + 1) / 2 then 2 + 2 * j.val
    else a + 4 + 2 * (j.val - (a + 1) / 2), by
    have hj := j.isLt
    unfold deletionCount at hj
    split <;> omega⟩

theorem selectedIndex_injective (a b : ℕ) : Function.Injective (selectedIndex a b) := by
  intro j k h
  have he := congrArg Fin.val h
  have hj := j.isLt
  have hk := k.isLt
  unfold deletionCount at hj hk
  apply Fin.ext
  simp only [selectedIndex] at he
  split at he <;> split at he <;> omega

theorem selectedIndex_avoids_endpoints (a b : ℕ) (j : Fin (deletionCount a b)) :
    (selectedIndex a b j).val ≠ 0 ∧ (selectedIndex a b j).val ≠ 1 ∧
    (selectedIndex a b j).val ≠ a + 2 ∧ (selectedIndex a b j).val ≠ a + 3 := by
  have hj := j.isLt
  unfold deletionCount at hj
  simp only [selectedIndex]
  split <;> omega

theorem selectedIndex_nonadjacent (a b : ℕ) (j k : Fin (deletionCount a b)) :
    finRotate (a + b + 4) (selectedIndex a b j) ≠ selectedIndex a b k := by
  intro heq
  have he := congrArg Fin.val heq
  rw [coe_finRotate] at he
  have hj := j.isLt
  have hk := k.isLt
  unfold deletionCount at hj hk
  have hk0 := (selectedIndex_avoids_endpoints a b k).1
  split at he
  · exact hk0 he.symm
  · simp only [selectedIndex] at he
    split at he <;> split at he <;> omega

def protectedDeletion (a b : ℕ) : IndependentDeletion (Fin (a + b + 4)) (deletionCount a b) :=
  independentDeletionOfEmbedding (finRotate (a + b + 4))
    ⟨selectedIndex a b, selectedIndex_injective a b⟩ (selectedIndex_nonadjacent a b)

theorem protectedDeletion_label_none (a b : ℕ) (i : Fin (a + b + 4))
    (hi : i.val = 0 ∨ i.val = 1 ∨ i.val = a + 2 ∨ i.val = a + 3) :
    (protectedDeletion a b).label i = none := by
  cases hl : (protectedDeletion a b).label i with
  | none => rfl
  | some j =>
    have hc := ((protectedDeletion a b).label_iff i j).mp hl
    have hv : (selectedIndex a b j).val = i.val := congrArg Fin.val hc
    have ha := selectedIndex_avoids_endpoints a b j
    omega

theorem protectedDeletion_threshold (a b d : ℕ) (hd : 1 ≤ d)
    (hn : 4 * d + 1 ≤ a + b + 4) : 2 * d - 2 < deletionCount a b := by
  exact cancellation_threshold d _ hd (two_path_count a b _ d hd rfl hn)

theorem protectedDeletion_leaves_four (a b : ℕ) (x : Cube (deletionCount a b)) :
    4 ≤ ((protectedDeletion a b).vertices x).card := by
  have hc := (protectedDeletion a b).vertices_card_exact x
  have ht : (Finset.univ.filter (fun j => x j = true)).card ≤ deletionCount a b := by
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  simp only [Fintype.card_fin] at hc
  have hb : deletionCount a b ≤ a + b := by unfold deletionCount; omega
  omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The numerical selection is connected to the actual geometric polygons.
Every state retains at least four vertices and has simple edges; each nonzero
state is smaller, while the number of choices exceeds the locality bound. -/
theorem protected_polygon_states (a b d : ℕ) (hd : 1 ≤ d)
    (hn : 4 * d + 1 ≤ a + b + 4)
    (P : CyclicPolygon (Fin (a + b + 4)) E)
    (hnext : P.next = finRotate (a + b + 4)) (hp : VertexGeneralPosition P.point) :
    2 * d - 2 < deletionCount a b ∧
    ∀ x : Cube (deletionCount a b),
      4 ≤ ((protectedDeletion a b).vertices x).card ∧
      (x ≠ zeroCube _ → ((protectedDeletion a b).vertices x).card < a + b + 4) ∧
      (P.delete (protectedDeletion a b) hnext.symm
        (by simp only [Fintype.card_fin]; omega) x).HasSimpleEdges := by
  refine ⟨protectedDeletion_threshold a b d hd hn, fun x => ?_⟩
  refine ⟨protectedDeletion_leaves_four a b x, ?_, ?_⟩
  · intro hx
    simpa using (protectedDeletion a b).vertices_strictly_smaller x hx
  · exact P.delete_simple_edges hp _ _ _ x

def protectedPolygon {a b : ℕ} (P : CyclicPolygon (Fin (a + b + 4)) E)
    (hnext : P.next = finRotate (a + b + 4)) (hn : 5 ≤ a + b + 4)
    (x : Cube (deletionCount a b)) : CyclicPolygon ((protectedDeletion a b).Retained x) E :=
  P.delete (protectedDeletion a b) hnext.symm (by simpa using hn) x

/-- Conditional crossing cancellation for actual polygon traces on a fixed
source. The projection/formula data are explicit remaining hypotheses.
The small-state vanishing assumption is the minimality premise. -/
theorem protected_polygon_jump_zero {T A G : Type*} [DecidableEq A] [AddCommGroup G]
    (a b d : ℕ) (hd : 1 ≤ d) (hn : 4 * d + 1 ≤ a + b + 4)
    (γ : T → E) (v : Set E → G)
    (P Q : CyclicPolygon (Fin (a + b + 4)) E)
    (hP : P.next = finRotate (a + b + 4)) (hQ : Q.next = finRotate (a + b + 4))
    (gpP : VertexGeneralPosition P.point) (gpQ : VertexGeneralPosition Q.point)
    (srcP : ∀ i, P.point i ∈ Set.range γ) (srcQ : ∀ i, Q.point i ∈ Set.range γ)
    (C : DiagramCrossing (deletionCount a b) A)
    (w : ∀ s : Finset A, SelectedData s → G) (selections : List (Finset A))
    (bounded : ∀ s ∈ selections, s.card ≤ d)
    (formulaP : ∀ x, v (protectedPolygon P hP (by omega) x).trace =
      gaussValue w selections (C.plus.diagram x))
    (formulaQ : ∀ x, v (protectedPolygon Q hQ (by omega) x).trace =
      gaussValue w selections (C.minus.diagram x))
    (small : ∀ (J : Type) [Fintype J] (R : CyclicPolygon J E),
      (∀ i, R.point i ∈ Set.range γ) → R.HasSimpleEdges →
      R.vertexCount < a + b + 4 → v R.trace = 0) :
    v P.trace = v Q.trace := by
  have hfive : 5 ≤ a + b + 4 := by omega
  have hc : altSum (deletionCount a b)
      (fun x => v (protectedPolygon P hP hfive x).trace -
        v (protectedPolygon Q hQ hfive x).trace) = 0 := by
    simpa only [formulaP, formulaQ] using
      gauss_jump_cancels C w selections bounded (protectedDeletion_threshold a b d hd hn)
  have hz := origin_eq_zero_of_cancellation _ hc (by
    intro x hx
    have hp0 : v (protectedPolygon P hP hfive x).trace = 0 := by
      apply small
      · exact P.delete_vertices_on_source _ _ _ γ srcP x
      · exact P.delete_simple_edges gpP _ _ _ x
      · simpa [CyclicPolygon.vertexCount, protectedPolygon] using
          P.delete_strictly_smaller (protectedDeletion a b) hP.symm
            (by simpa using hfive) x hx
    have hq0 : v (protectedPolygon Q hQ hfive x).trace = 0 := by
      apply small
      · exact Q.delete_vertices_on_source _ _ _ γ srcQ x
      · exact Q.delete_simple_edges gpQ _ _ _ x
      · simpa [CyclicPolygon.vertexCount, protectedPolygon] using
          Q.delete_strictly_smaller (protectedDeletion a b) hQ.symm
            (by simpa using hfive) x hx
    rw [hp0, hq0, sub_self])
  have hpz := P.delete_zero_trace (protectedDeletion a b) hP.symm (by simpa using hfive)
  have hqz := Q.delete_zero_trace (protectedDeletion a b) hQ.symm (by simpa using hfive)
  simp only [protectedPolygon, hpz, hqz] at hz
  exact sub_eq_zero.mp hz

/-- The numerical count now supplies an actual independent family avoiding all
four endpoints, with enough choices for cancellation. -/
theorem protected_selection_exists (a b d : ℕ) (hd : 1 ≤ d)
    (hn : 4 * d + 1 ≤ a + b + 4) :
    ∃ D : IndependentDeletion (Fin (a + b + 4)) (deletionCount a b),
      D.next = finRotate (a + b + 4) ∧
      (∀ i, i.val = 0 ∨ i.val = 1 ∨ i.val = a + 2 ∨ i.val = a + 3 → D.label i = none) ∧
      2 * d - 2 < deletionCount a b :=
  ⟨protectedDeletion a b, rfl, protectedDeletion_label_none a b,
    protectedDeletion_threshold a b d hd hn⟩

end
end KnotRemanence
