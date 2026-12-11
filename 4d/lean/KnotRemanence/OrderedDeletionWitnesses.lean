module

public import KnotRemanence.NumberedPolygons
public import KnotRemanence.DeletionLinearOrder
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

variable {n r : ℕ}

def IndependentDeletion.retainedIndexOrder (D : IndependentDeletion (Fin n) r) (x : Cube r) :
    Fin ((D.vertices x).card) ≃ D.Retained x :=
  ((D.vertices x).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by simp [IndependentDeletion.vertices,IndependentDeletion.Retained]))

theorem IndependentDeletion.retainedIndexOrder_strictMono (D : IndependentDeletion (Fin n) r)
    (x : Cube r) : StrictMono (fun i => (D.retainedIndexOrder x i).val) :=
  ((D.vertices x).orderEmbOfFin rfl).strictMono

/-- The retained order follows the original cycle: the first later
surviving vertex is the successor, with a wrap to the least vertex. -/
theorem IndependentDeletion.retained_successor_order (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hrot : D.next = finRotate n) (x : Cube r) (i : D.Retained x) :
    let j := D.retainedNext x i
    (i.val < j.val ∧ ∀ k : D.Retained x, i.val < k.val → j.val ≤ k.val) ∨
      (j.val < i.val ∧ (∀ k : D.Retained x, k.val ≤ i.val) ∧
        ∀ k : D.Retained x, j.val ≤ k.val) := by
  let j := D.retainedNext x i
  change (i.val < j.val ∧ _) ∨ (j.val < i.val ∧ _)
  obtain ⟨e,he,hs,ht⟩ := D.successor_has_active_edge x i.val i.property
  change D.edgeEnd e = j.val at ht
  have hw := D.edgeEnd_wrap hn hrot e
  rw [hs,ht] at hw
  have hstep := deletionEdgeStep_bounds e
  have hkbound (k : D.Retained x) (hk : i.val < k.val) :
      i.val.val + deletionEdgeStep e ≤ k.val.val := by
    obtain ⟨f,hf,hfs,_⟩ := D.successor_has_active_edge x k.val k.property
    have hh := D.active_edge_intervals_ordered hn hrot x he hf (by rw [hs,hfs]; exact hk)
    rwa [hs,hfs] at hh
  rcases hw with h | h
  · exact Or.inl ⟨show i.val.val < j.val.val by omega,fun k hk =>
      show j.val.val ≤ k.val.val from h ▸ hkbound k hk⟩
  · have hi : i.val.val < n := i.val.isLt
    have hj : j.val.val < n := j.val.isLt
    refine Or.inr ⟨show j.val.val < i.val.val by omega,?_ ,?_⟩
    · intro k
      by_contra! hk
      have hk' := hkbound k hk
      have hkn := k.val.isLt
      omega
    · intro k
      by_contra! hk
      have hk0 : k.val.val = 0 := by change k.val.val < j.val.val at hk; omega
      have hcut := D.active_edge_before_cut hn hrot x k.val hk0 k.property e he
      rw [hs] at hcut
      change k.val.val < j.val.val at hk
      omega

theorem IndependentDeletion.retainedIndexOrder_next (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hrot : D.next = finRotate n) (x : Cube r)
    (i : Fin ((D.vertices x).card)) :
    D.retainedIndexOrder x (finRotate _ i) = D.retainedNext x (D.retainedIndexOrder x i) := by
  let e := D.retainedIndexOrder x
  let j := D.retainedNext x (e i)
  let k := e.symm j
  have hk : e k = j := e.apply_symm_apply _
  have ho := D.retained_successor_order hn hrot x (e i)
  change ((e i).val < j.val ∧ _) ∨ (j.val < (e i).val ∧ _) at ho
  have hmono := D.retainedIndexOrder_strictMono x
  have hcard : 0 < (D.vertices x).card := i.pos
  letI : NeZero (D.vertices x).card := ⟨hcard.ne'⟩
  have hrotval : (finRotate _ i).val = if i.val+1=(D.vertices x).card then 0 else i.val+1 := by
    have h3 := D.three_vertices_remain (by simpa using hn) x
    rw [finRotate_apply,Fin.val_add_eq_ite]
    have h1 : (1 : Fin (D.vertices x).card).val = 1 :=
      by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1 < (D.vertices x).card by omega)]
    rw [h1]
    have hi := i.isLt
    split <;> split <;> omega

  change e (finRotate _ i) = j
  rw [← hk]
  apply congrArg e
  apply Fin.ext
  rw [hrotval]
  rcases ho with ⟨hi,hmin⟩ | ⟨hj,hmax,hmin⟩
  · rw [← hk] at hi
    have hik : i < k := (hmono.lt_iff_lt).mp hi
    have hni : i.val + 1 ≠ (D.vertices x).card := by
      have h := k.isLt
      change i.val < k.val at hik
      omega
    simp only [hni,ite_false]
    let l : Fin ((D.vertices x).card) := ⟨i.val+1,by
      have h := k.isLt
      change i.val < k.val at hik
      omega⟩
    have hil : i < l := by exact Nat.lt_succ_self _
    have hl := hmin (e l) (hmono hil)
    change j.val ≤ (e l).val at hl
    rw [← hk] at hl
    have hkle := hmono.le_iff_le.mp hl
    change k.val ≤ l.val at hkle
    change i.val < k.val at hik
    dsimp [l] at hkle
    omega
  · have hlast : i.val+1=(D.vertices x).card := by
      by_contra h
      let l : Fin ((D.vertices x).card) := ⟨i.val+1,by have := i.isLt; omega⟩
      have hlt : i < l := Nat.lt_succ_self _
      exact (not_le_of_gt (hmono hlt)) (hmax (e l))
    simp only [hlast,ite_true]
    have hh := hmin (e 0)
    change j.val ≤ (e 0).val at hh
    rw [← hk] at hh
    have he := hmono.le_iff_le.mp hh
    change k.val ≤ (0 : Fin ((D.vertices x).card)).val at he
    simpa using (Nat.eq_zero_of_le_zero he).symm

/-- An actual deletion of ordered source vertices has a strictly
increasing enumeration of exactly the retained nodes, and the trace of
that enumeration is the geometric deletion trace. -/
theorem ordered_deletion_is_numbered {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ → E) (a b : ℝ) (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (D : IndependentDeletion (Fin n) r) (hrot : D.next = finRotate n) (hn : 5 ≤ n)
    (x : Cube r) :
    let k := (D.vertices x).card
    ∃ (hk : 3 ≤ k) (w : Fin k → ℝ), w ∈ orderedParameterChamber k a b ∧
      (numberedPolygon hk (fun i => γ (w i))).trace =
        ((numberedPolygon (by omega) (fun i => γ (u i))).delete D hrot (by simpa using hn) x).trace ∧
      ∃ emb : Fin k ↪ Fin n, ∀ i, w i = u (emb i) := by
  let Q := (numberedPolygon (show 3 ≤ n by omega) (fun i => γ (u i))).delete D hrot (by simpa using hn) x
  let k := (D.vertices x).card
  let e := D.retainedIndexOrder x
  have hk : 3 ≤ k := by simpa only [k,← D.retained_card] using Q.at_least_three
  let emb : Fin k ↪ Fin n := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let w := u ∘ emb
  refine ⟨hk,w,⟨hu.1.comp (D.retainedIndexOrder_strictMono x),fun i => hu.2 (emb i)⟩,?_,emb,
    fun _ => rfl⟩
  have heq : numberedPolygon hk (fun i => γ (w i)) = Q.reindex e := by
    have hnext : (Q.reindex e).next = finRotate k := by
      apply Equiv.ext
      intro i
      change e.symm (D.retainedNext x (e i)) = finRotate _ i
      rw [← D.retainedIndexOrder_next hn hrot x i]
      exact e.symm_apply_apply _
    have hp : (numberedPolygon hk (fun i => γ (w i))).point = (Q.reindex e).point := rfl
    exact CyclicPolygon.eq_of_point_next_eq hp hnext.symm
  rw [heq,Q.reindex_trace]

end
end KnotRemanence
