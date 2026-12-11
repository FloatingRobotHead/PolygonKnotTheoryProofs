module

public import KnotRemanence.OrderedDeletionWitnesses
public import KnotRemanence.PolygonCrossing

@[expose] public section
namespace KnotRemanence
noncomputable section

/-- Rotate the two protected edges into the standard two-path layout and
transport the alternating selection back to the original labels. -/
theorem arbitrary_protected_selection {n d : ℕ} (hd : 1 ≤ d) (hn : 4*d < n)
    (P : CyclicPolygon (Fin n) Point3) (hrot : P.next = finRotate n)
    {i j : Fin n} (h : P.Nonadjacent i j) :
    ∃ r > 2*d-2, ∃ D : IndependentDeletion (Fin n) r, D.next = P.next ∧
      D.label i = none ∧ D.label (P.next i) = none ∧
      D.label j = none ∧ D.label (P.next j) = none := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let k := j-i
  have hk : j = k+i := by simp [k]
  have hk0 : k.val ≠ 0 := by
    intro hv
    have he : k = 0 := Fin.ext (by simpa using hv)
    have hm : j = i := by rw [hk,he,zero_add]
    exact h.1 hm.symm
  have hk1 : k.val ≠ 1 := by
    intro hv
    have h1 : (1 : Fin n).val = 1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<n by omega)]
    have he : k = 1 := Fin.ext (hv.trans h1.symm)
    apply h.2.1
    rw [hrot,finRotate_apply,hk,he,add_comm]
  have htop : k.val+1 ≠ n := by
    intro he
    have hzero : k+1 = (0 : Fin n) := by
      apply Fin.ext
      have h1 : (1 : Fin n).val = 1 := by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n by omega)]
      rw [Fin.val_add,h1,he,Nat.mod_self]
      simp
    apply h.2.2
    rw [hrot,finRotate_apply,hk,add_right_comm,hzero,zero_add]
  let a := k.val-2
  let b := n-k.val-2
  have hklt := k.isLt
  have hab : a+b+4 = n := by dsimp [a,b]; omega
  have ha : a+2 = k.val := by dsimp [a]; omega
  let e : Fin (a+b+4) ≃ Fin n := (finCongr hab).trans (finCycle i)
  have he (u : Fin (a+b+4)) : e u = Fin.cast hab u + i := rfl
  have he_next (u : Fin (a+b+4)) : e (finRotate _ u) = finRotate n (e u) := by
    rw [he,he,finRotate_apply,finRotate_apply]
    have heq : Fin.cast hab (u+1) = Fin.cast hab u + 1 := by
      apply Fin.ext
      simp [Fin.val_add,Fin.val_one,hab]
    rw [heq,add_right_comm]
  let D₀ := protectedDeletion a b
  let chosen : Fin (deletionCount a b) ↪ Fin n := ⟨e ∘ D₀.chosen,e.injective.comp D₀.chosen_injective⟩
  have hsep : ∀ s t, finRotate n (chosen s) ≠ chosen t := by
    intro s t hh
    change finRotate n (e (selectedIndex a b s)) = e (selectedIndex a b t) at hh
    rw [← he_next] at hh
    exact selectedIndex_nonadjacent a b s t (e.injective hh)
  let D := independentDeletionOfEmbedding (finRotate n) chosen hsep
  have he0 : e 0 = i := by
    rw [he]
    have hm : Fin.cast hab (0 : Fin (a+b+4)) = 0 := by apply Fin.ext; simp
    rw [hm,zero_add]
  let right : Fin (a+b+4) := ⟨a+2,by omega⟩
  have heR : e right = j := by
    rw [he]
    have hm : Fin.cast hab right = k := Fin.ext ha
    rw [hm, ← hk]
  have hkeep (u : Fin (a+b+4)) (hu : u.val = 0 ∨ u.val = 1 ∨ u.val = a+2 ∨ u.val = a+3) :
      D.label (e u) = none := by
    cases hlabel : D.label (e u) with
    | none => rfl
    | some t =>
      have hh := e.injective ((D.label_iff _ _).mp hlabel)
      have hj := congrArg Fin.val hh
      have hnot := selectedIndex_avoids_endpoints a b t
      rcases hu with h | h | h | h
      · exact (hnot.1 (hj.trans h)).elim
      · exact (hnot.2.1 (hj.trans h)).elim
      · exact (hnot.2.2.1 (hj.trans h)).elim
      · exact (hnot.2.2.2 (hj.trans h)).elim
  refine ⟨deletionCount a b,protectedDeletion_threshold a b d hd (by omega),D,hrot.symm,?_⟩
  refine ⟨he0 ▸ hkeep 0 (by simp),?_ ,heR ▸ hkeep right (by simp [right]),?_⟩
  · rw [hrot,← he0,← he_next]
    exact hkeep _ (Or.inr (Or.inl (by simp)))
  · rw [hrot,← heR,← he_next]
    apply hkeep
    right; right; right
    have hlt : right.val < a+b+3 := by change a+2 < a+b+3; omega
    rw [finRotate_apply,Fin.val_add_one_of_lt hlt]

end
end KnotRemanence
