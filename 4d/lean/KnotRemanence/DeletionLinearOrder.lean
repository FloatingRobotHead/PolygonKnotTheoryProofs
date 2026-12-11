module

public import KnotRemanence.ProtectedSelection
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace KnotRemanence
noncomputable section

variable {n r : ℕ}

def deletionEdgeStep : DeletionEdge (Fin n) r → ℕ
  | .inl _ => 1
  | .inr _ => 2

theorem deletionEdgeStep_bounds (e : DeletionEdge (Fin n) r) :
    1 ≤ deletionEdgeStep e ∧ deletionEdgeStep e ≤ 2 := by
  cases e <;> simp [deletionEdgeStep]

theorem IndependentDeletion.edgeEnd_wrap (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n) (e : DeletionEdge (Fin n) r) :
    (D.edgeStart e).val + deletionEdgeStep e = (D.edgeEnd e).val ∨
    (D.edgeStart e).val + deletionEdgeStep e = (D.edgeEnd e).val + n := by
  letI : NeZero n := ⟨by omega⟩
  have h₁ (i : Fin n) : D.next i = i + 1 := hnext ▸ finRotate_apply i
  cases e with
  | inl i =>
    change i.val+1 = (D.next i).val ∨ i.val+1 = (D.next i).val+n
    rw [h₁,Fin.val_add_eq_ite]
    have h1v : (1 : Fin n).val = 1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<n by omega)]
    rw [h1v]
    split <;> omega
  | inr a =>
    let i := D.next.symm (D.chosen a)
    have h : D.next i = D.chosen a := D.next.apply_symm_apply _
    have h₂ : D.next (D.chosen a) = i + 2 := by
      rw [← h,h₁,h₁,add_assoc]
      congr 1
      apply Fin.ext
      simp [Fin.val_add,Fin.val_one,Fin.val_natCast,Nat.mod_eq_of_lt (show 1<n by omega),
        Nat.mod_eq_of_lt (show 2<n by omega)]
    change i.val+2 = (D.next (D.chosen a)).val ∨ i.val+2 = (D.next (D.chosen a)).val+n
    rw [h₂,Fin.val_add_eq_ite]
    have h2v : (2 : Fin n).val = 2 := by simp [Fin.val_natCast, Nat.mod_eq_of_lt (show 2<n by omega)]
    rw [h2v]
    split <;> omega

theorem IndependentDeletion.edgeStart_ne_edgeEnd (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n) (e : DeletionEdge (Fin n) r) :
    D.edgeStart e ≠ D.edgeEnd e := by
  intro h
  have hw := D.edgeEnd_wrap hn hnext e
  rw [h] at hw
  have hs := deletionEdgeStep_bounds e
  omega

theorem IndependentDeletion.edge_of_start_end_eq (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n) {e f : DeletionEdge (Fin n) r}
    (hs : D.edgeStart e = D.edgeStart f) (ht : D.edgeEnd e = D.edgeEnd f) : e = f := by
  have he := D.edgeEnd_wrap hn hnext e
  rw [hs,ht] at he
  have hf := D.edgeEnd_wrap hn hnext f
  have he' := deletionEdgeStep_bounds e
  have hf' := deletionEdgeStep_bounds f
  have hstep : deletionEdgeStep e = deletionEdgeStep f := by omega
  cases e with
  | inl i =>
    cases f with
    | inl k => exact congrArg Sum.inl hs
    | inr k => simp [deletionEdgeStep] at hstep
  | inr i =>
    cases f with
    | inl k => simp [deletionEdgeStep] at hstep
    | inr k => exact congrArg Sum.inr (D.chosen_injective (D.next.symm.injective hs))

theorem IndependentDeletion.edge_no_reverse (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n) {e f : DeletionEdge (Fin n) r}
    (hs : D.edgeStart e = D.edgeEnd f) (ht : D.edgeEnd e = D.edgeStart f) : False := by
  have he := D.edgeEnd_wrap hn hnext e
  have hf := D.edgeEnd_wrap hn hnext f
  rw [hs,ht] at he
  have he' := deletionEdgeStep_bounds e
  have hf' := deletionEdgeStep_bounds f
  omega

theorem IndependentDeletion.active_edge_start_injective
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hnext : D.next = finRotate n)
    (x : Cube r) {e f : DeletionEdge (Fin n) r}
    (ha : D.edgeActive e x = true) (hb : D.edgeActive f x = true)
    (h : D.edgeStart e = D.edgeStart f) : e = f := by
  apply D.edge_of_start_end_eq hn hnext h
  rw [← (D.active_edge_is_successor x e ha).2,← (D.active_edge_is_successor x f hb).2,h]

/-- The parameter on a surviving edge is read linearly from the retained
vertex 0. A shortcut could pass through the cut only by deleting that vertex. -/
theorem IndependentDeletion.active_edge_before_cut (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n) (x : Cube r) (i₀ : Fin n)
    (h₀ : i₀.val = 0) (hretain : D.removed x i₀ = false)
    (e : DeletionEdge (Fin n) r) (ha : D.edgeActive e x = true) :
    (D.edgeStart e).val + deletionEdgeStep e ≤ n := by
  cases e with
  | inl i =>
    have hi := i.isLt
    change i.val+1 ≤ n
    omega
  | inr a =>
    let i := D.next.symm (D.chosen a)
    change i.val+2 ≤ n
    by_contra! h
    have hi := i.isLt
    have hw := D.edgeEnd_wrap hn hnext (.inl i)
    change i.val+1 = (D.next i).val ∨ i.val+1 = (D.next i).val+n at hw
    have hni := (D.next i).isLt
    have hei : D.next i = i₀ := Fin.ext (by omega)
    have hj : D.chosen a = i₀ := (D.next.apply_symm_apply _).symm.trans hei
    have hremoved := (D.removed_chosen x a).trans ((D.shortcut_active_iff x a).mp ha)
    rw [hj,hretain] at hremoved
    contradiction

/-- In each deletion state, distinct active edges are ordered by their
original start indices. The interior parameters of the earlier edge are
strictly before those of the later one. -/
theorem IndependentDeletion.active_edge_intervals_ordered (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n) (x : Cube r)
    {e f : DeletionEdge (Fin n) r} (ha : D.edgeActive e x = true) (hb : D.edgeActive f x = true)
    (hlt : (D.edgeStart e).val < (D.edgeStart f).val) :
    (D.edgeStart e).val + deletionEdgeStep e ≤ (D.edgeStart f).val := by
  cases e with
  | inl i => simp only [IndependentDeletion.edgeStart,deletionEdgeStep] at hlt ⊢; omega
  | inr a =>
    let i := D.next.symm (D.chosen a)
    change i.val < (D.edgeStart f).val at hlt
    change i.val+2 ≤ (D.edgeStart f).val
    by_contra! h
    have he : i.val+1 = (D.edgeStart f).val := by omega
    have hw := D.edgeEnd_wrap hn hnext (.inl i)
    change i.val+1 = (D.next i).val ∨ i.val+1 = (D.next i).val+n at hw
    have hf := (D.edgeStart f).isLt
    have hnext' : D.next i = D.edgeStart f := Fin.ext (by omega)
    have hchosen : D.chosen a = D.edgeStart f := (D.next.apply_symm_apply _).symm.trans hnext'
    have hremoved := (D.removed_chosen x a).trans ((D.shortcut_active_iff x a).mp ha)
    rw [hchosen,(D.active_edge_is_successor x f hb).1] at hremoved
    contradiction

end
end KnotRemanence
