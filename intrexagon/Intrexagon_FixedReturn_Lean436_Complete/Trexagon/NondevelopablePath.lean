import TrexagonCompat
import Trefoil.Cube

namespace Trefoil.Nondevelopable

def before {n} (c : Fin n → Bool) (s : Bool) (i : Fin n) := corner c s (i.val+1)
def after {n} (c : Fin n → Bool) (s : Bool) (i : Fin n) := corner c s i.val

theorem displaced_iff {n} (c : Fin n → Bool) (s : Bool) (i j : Fin n) :
    before c s i j ≠ s ↔ c j = s ∧ i < j := by
  dsimp [before,corner]
  by_cases same : c j = s <;> by_cases later : i.val < j.val <;>
    simp [same,later,show (i.val+1 ≤ j.val) ↔ i.val<j.val from Iff.rfl,Fin.lt_def] <;>
    cases s <;> decide

theorem path_flip {n} (c : Fin n → Bool) (i : Fin n) :
    before c (c i) i i = c i ∧ after c (c i) i i = !(c i) ∧
    ∀ j, j ≠ i → before c (c i) i j = after c (c i) i j := by
  refine ⟨by simp [before,corner],by simp [after,corner],?_⟩
  intro j ne
  have diff : j.val ≠ i.val := fun e => ne (Fin.ext e)
  have same : (i.val+1 ≤ j.val) ↔ i.val ≤ j.val := by omega
  simp [before,after,corner,same]

theorem same_status_of_path_flips {n} (c : Fin n → Bool) (P : (Fin n → Bool) → Prop)
    (step : ∀ i, P (before c (c i) i) ↔ P (after c (c i) i)) :
    P (fun _ => true) ↔ P (fun _ => false) := by
  have path (s : Bool) (k : Nat) (hk : k ≤ n) :
      P (corner c s k) ↔ P (corner c s 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      apply Iff.trans _ (ih (by omega))
      by_cases same : c i = s
      · exact same ▸ step i
      · have eq : corner c s (k+1) = corner c s k := by
          funext j
          by_cases e : j = i
          · subst j; simp [corner,same]
          · have ne : j.val ≠ k := fun h => e (Fin.ext h)
            have h : (k+1 ≤ j.val) ↔ (k ≤ j.val) := by omega
            simp [corner,h]
        rw [eq]
  have pos := path true n (Nat.le_refl n)
  have neg := path false n (Nat.le_refl n)
  rw [corner_start,corner_meet] at pos
  rw [corner_start] at neg
  exact pos.trans neg.symm

theorem exists_status_changing_site {n} (c : Fin n → Bool) (P : (Fin n → Bool) → Prop)
    (left : P (fun _ => true)) (right : ¬P (fun _ => false)) :
    ∃ i, ¬(P (before c (c i) i) ↔ P (after c (c i) i)) := by
  apply Classical.byContradiction
  intro h
  apply right
  apply (same_status_of_path_flips c P _).mp left
  intro i; exact Classical.byContradiction (fun bad => h ⟨i,bad⟩)

end Trefoil.Nondevelopable
