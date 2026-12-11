import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

/-!
# Choosing cuts in source order

The induction installs each new cut after all smaller source indices. Its
protected set contains every event of an earlier cut. Consequently later cuts
can be restored at an earlier cut's event, even though the chronological order
of the events need not agree with the source order.
-/

namespace Trefoil.Intrexagon

open Set

/-- Finite choice with distinct event times and protection of all previously
chosen events. `protect j c t` records the geometric clearance of the new cut
`c` at an earlier cut's actual return time `t`. -/
theorem choose_source_ordered_events {ι α β : Type*} [LinearOrder ι] [Nonempty α]
    (events : ι → α → Set β) (valid : ι → α → Prop)
    (protect : ι → α → β → Prop) (F : Finset ι)
    (chooseOne : ∀ i ∈ F, ∀ bad : Set β, bad.Finite →
      ∃ x, valid i x ∧ (events i x).Finite ∧ Disjoint (events i x) bad ∧
        ∀ t ∈ bad, protect i x t) :
    ∃ c : ι → α,
      (∀ i ∈ F, valid i (c i) ∧ (events i (c i)).Finite) ∧
      (F : Set ι).PairwiseDisjoint (fun i => events i (c i)) ∧
      ∀ i ∈ F, ∀ j ∈ F, i < j → ∀ t ∈ events i (c i), protect j (c j) t := by
  classical
  induction F using Finset.induction_on_max with
  | empty =>
    exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp,by simp⟩
  | @insert i F before ih =>
    obtain ⟨c,ok,apart,oldProtection⟩ := ih
      (fun j hj => chooseOne j (Finset.mem_insert_of_mem hj))
    have fresh : i ∉ F := fun hi => lt_irrefl i (before i hi)
    let bad := ⋃ j ∈ (F : Set ι), events j (c j)
    obtain ⟨x,validX,finiteX,apartX,protectX⟩ := chooseOne i
      (Finset.mem_insert_self ..) bad (F.finite_toSet.biUnion (fun j hj => (ok j hj).2))
    let next := Function.update c i x
    have old {j} (hj : j ∈ F) : next j = c j :=
      Function.update_of_ne (show j ≠ i from fun h => fresh (h ▸ hj)) ..
    have newI : next i = x := Function.update_self ..
    refine ⟨next,?_,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [newI] using And.intro validX finiteX
      · simpa only [old hj] using ok j hj
    · intro j hj k hk different
      change Disjoint (events j (next j)) (events k (next k))
      rcases Finset.mem_insert.mp hj with rfl | hj <;>
        rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (different rfl).elim
      · rw [newI,old hk]
        exact apartX.mono_right (subset_iUnion₂_of_subset k hk Subset.rfl)
      · rw [old hj,newI]
        exact (apartX.mono_right (subset_iUnion₂_of_subset j hj Subset.rfl)).symm
      · rw [old hj,old hk]
        exact apart hj hk different
    · intro j hj k hk order t event
      rcases Finset.mem_insert.mp hj with rfl | hj <;>
        rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (lt_irrefl _ order).elim
      · exact (lt_asymm order (before k hk)).elim
      · rw [newI]
        apply protectX t
        exact mem_iUnion₂.mpr ⟨j,hj,by simpa only [old hj] using event⟩
      · rw [old hk]
        exact oldProtection j hj k hk order t (by simpa only [old hj] using event)

end Trefoil.Intrexagon
