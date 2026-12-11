import ActualPullShadow
import ChosenPull
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open GPVPositionedWord GPVPositionedWord.ChordSplit
noncomputable section

variable {n : ℕ} {S : OneHole.PeriodicShadow n}

/-- Recover the old label of the moved pivot and distinguish just the two
new labels. The negative and positive moving offsets correspond to false
and true, respectively. -/
def oldOrNew (E : Selected S) : PullLabel E ≃ (Fin n ⊕ Bool) where
  toFun
    | .inl j => .inl j.val
    | .inr none => .inl E.i
    | .inr (some b) => .inr b
  invFun
    | .inl j => if h : j=E.i then .inr none else .inl ⟨j,h⟩
    | .inr b => .inr (some b)
  left_inv := by
    rintro (j|(_|b))
    · simp [j.property]
    · simp
    · rfl
  right_inv := by
    rintro (j|b)
    · by_cases h : j=E.i <;> simp [h]
    · rfl

def wordLabel (E : Selected S) : PullLabel E ≃ (Fin n ⊕ Fin 2) :=
  (oldOrNew E).trans (Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm)

@[simp] theorem wordLabel_survivor (E : Selected S) (j : {i : Fin n // i≠E.i}) :
    wordLabel E (.inl j)=.inl j.val := rfl

@[simp] theorem wordLabel_pivot (E : Selected S) : wordLabel E (.inr none)=.inl E.i := rfl

@[simp] theorem wordLabel_fresh_false (E : Selected S) : wordLabel E (.inr (some false))=.inr 0 := rfl

@[simp] theorem wordLabel_fresh_true (E : Selected S) : wordLabel E (.inr (some true))=.inr 1 := rfl

variable (W : GPVPositionedWord) (sg : ℕ → Bool) {a : ℕ} (ha : a∈W.arrows) (c : ℕ) (e : Bool)

include ha in
theorem child_active_mem (i : ℕ) :
    i∈(PullValue.child W sg a c e).arrows ∪ (PullValue.child W sg a c e).chordLabels ↔
      i∈W.arrows ∪ W.chordLabels ∨ i=W.fresh ∨ i=W.fresh+1 := by
  change i∈(W.arrows.erase a ∪ packet W a) ∪ W.chordLabels ↔ _
  simp only [Finset.mem_union,Finset.mem_erase,packet,Finset.mem_insert,Finset.mem_singleton]
  by_cases h : i=a
  · subst i; simp [ha]
  · aesop

private def childName : (W.ActiveLabel ⊕ Bool) → ℕ
  | .inl j => j.val
  | .inr false => W.fresh
  | .inr true => W.fresh+1

private theorem childName_injective : Function.Injective (childName W) := by
  have side (j : W.ActiveLabel) (k : ℕ) : j.val≠W.fresh+k := fun h => W.fresh_not_mem k (h ▸ j.property)
  rintro (j|(_|_)) (k|(_|_)) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (side j 0 h).elim
  · exact (side j 1 h).elim
  · exact (side k 0 h.symm).elim
  · rfl
  · change W.fresh = W.fresh+1 at h; omega
  · exact (side k 1 h.symm).elim
  · change W.fresh+1 = W.fresh at h; omega
  · rfl

include ha in
/-- Relabel the two new geometric crossings by the exact fresh names
appearing in the signed reducer's child. -/
def childNames : (W.ActiveLabel ⊕ Bool) ≃ (PullValue.child W sg a c e).ActiveLabel := by
  let F := fun s : W.ActiveLabel ⊕ Bool => (⟨childName W s,(child_active_mem W sg ha c e _).mpr (by
    rcases s with i|(_|_)
    · exact Or.inl i.property
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl))⟩ : (PullValue.child W sg a c e).ActiveLabel)
  refine Equiv.ofBijective F ⟨fun x y eq => childName_injective W (congrArg Subtype.val eq),?_⟩
  intro j
  rcases (child_active_mem W sg ha c e _).mp j.property with h|h|h
  · exact ⟨.inl ⟨j.val,h⟩,Subtype.ext rfl⟩
  · exact ⟨.inr false,Subtype.ext h.symm⟩
  · exact ⟨.inr true,Subtype.ext h.symm⟩

variable {E : Selected S} (L : W.ActiveLabel ≃ Fin n)

include ha in
def geometricChildNames : PullLabel E ≃ (PullValue.child W sg a c e).ActiveLabel :=
  ((oldOrNew E).trans (Equiv.sumCongr L.symm (Equiv.refl Bool))).trans (childNames W sg ha c e)

theorem geometricChildNames_old (j : {j : Fin n // j≠E.i}) :
    ((geometricChildNames W sg ha c e L) (.inl j)).val=(L.symm j.val).val := rfl

theorem geometricChildNames_pivot :
    ((geometricChildNames (E:=E) W sg ha c e L) (.inr none)).val=(L.symm E.i).val := rfl

theorem geometricChildNames_fresh (b : Bool) :
    ((geometricChildNames (E:=E) W sg ha c e L) (.inr (some b))).val =
      if b then W.fresh+1 else W.fresh := by cases b <;> rfl

include ha in
/-- Child labels in precisely the indexing used by the target shadow. -/
def childShadowIndex (E : Selected S) :
    (PullValue.child W sg a c e).ActiveLabel ≃ Fin (n+2) :=
  (geometricChildNames (E:=E) W sg ha c e L).symm.trans (Fintype.equivFinOfCardEq (card_pull_label E))

/-- The natural-number names in the reducer and the geometric labels
produce identical integer positions at each of the child's endpoints. -/
theorem child_position (hi : (L.symm E.i).val=a) (hj : (L.symm E.j).val=c)
    (k : PullLabel E) (b : Bool) :
    (PullValue.child W sg a c e).pos ((geometricChildNames W sg ha c e L k).val,b) =
      chordPullPosition (fun q : Fin n × Bool => W.pos ((L.symm q.1).val,q.2))
        E.i E.j e (PullRule.pairing sg a c e) (wordLabel E k,b) := by
  have old_fresh (j : W.ActiveLabel) (v : ℕ) : j.val≠W.fresh+v := fun eq => W.fresh_not_mem v (eq ▸ j.property)
  rcases k with k|(_|(_|_))
  · have va : (L.symm k.val).val≠a := fun eq =>
      k.property (L.symm.injective (Subtype.ext (eq.trans hi.symm)))
    have nf : (L.symm k.val).val≠W.fresh := old_fresh _ 0
    rw [geometricChildNames_old,wordLabel_survivor]
    simp [PullValue.child,ChordSplit.branch,GPVPositionedWord.pull,nf,
      old_fresh (L.symm k.val) 1,chordPullPosition,va,k.property]
  · have fa : (L.symm E.i).val≠W.fresh := old_fresh _ 0
    have fb := old_fresh (L.symm E.i) 1
    rw [hi] at fa fb
    rw [geometricChildNames_pivot,hi,wordLabel_pivot]
    simp [PullValue.child,ChordSplit.branch,GPVPositionedWord.pull,fa,fb,chordPullPosition,hi,hj]
  · rw [geometricChildNames_fresh,wordLabel_fresh_false]
    simp [PullValue.child,ChordSplit.branch,GPVPositionedWord.pull,chordPullPosition,hi,hj]
  · rw [geometricChildNames_fresh,wordLabel_fresh_true]
    simp [PullValue.child,ChordSplit.branch,GPVPositionedWord.pull,chordPullPosition,hi,hj]

end
end KnotRemanence.Oriented.EdgeStrip.Selected
