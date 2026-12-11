import TrexagonCompat
import Std

namespace Trefoil

def corner {n : Nat} (color : Fin n → Bool) (side : Bool) (k : Nat) (i : Fin n) : Bool :=
  if k ≤ i.val ∧ color i = side then !side else side

theorem corner_start {n} (c : Fin n → Bool) (s : Bool) :
    corner c s n = fun _ => s := by
  funext i
  simp [corner, Nat.not_le_of_lt i.isLt]

theorem corner_meet {n} (c : Fin n → Bool) : corner c true 0 = corner c false 0 := by
  funext i
  cases h : c i <;> simp [corner, h]

theorem color_path {n} (c : Fin n → Bool) (s : Bool) (status : (Fin n → Bool) → Prop)
    (allowed : ∀ (i : Fin n) (u v : Fin n → Bool), c i = s →
      u i = s → v i = !s → (∀ j, j ≠ i → u j = v j) →
      (∀ j, u j ≠ s → c j = s ∧ i.val < j.val) → (status u ↔ status v))
    (k : Nat) (hk : k ≤ n) : status (corner c s k) ↔ status (corner c s 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkn : k < n := by omega
    let i : Fin n := ⟨k, hkn⟩
    have step : status (corner c s (k+1)) ↔ status (corner c s k) := by
      by_cases hc : c i = s
      · apply allowed i _ _ hc
        · simp [corner, i, show ¬k + 1 ≤ k by omega]
        · simp [corner, show k ≤ i.val from Nat.le_refl k, hc]
        · intro j hj
          have hne : j.val ≠ k := fun he => hj (Fin.ext he)
          have h : (k + 1 ≤ j.val) ↔ k ≤ j.val := by omega
          simp only [corner, h]
        · intro j hj
          by_cases h : k + 1 ≤ j.val ∧ c j = s
          · exact ⟨h.2, h.1⟩
          · simp [corner, h] at hj
            exact ⟨hj.2, hj.1⟩
      · have he : corner c s (k+1) = corner c s k := by
          funext j
          by_cases hj : j = i
          · subst j; simp [corner, hc]
          · have hne : j.val ≠ k := fun he => hj (Fin.ext he)
            have h : (k + 1 ≤ j.val) ↔ k ≤ j.val := by omega
            simp only [corner, h]
        rw [he]
    exact step.trans (ih (by omega))

theorem uniform_corners {n} (c : Fin n → Bool) (status : (Fin n → Bool) → Prop)
    (allowed : ∀ (s : Bool) (i : Fin n) (u v : Fin n → Bool), c i = s →
      u i = s → v i = !s → (∀ j, j ≠ i → u j = v j) →
      (∀ j, u j ≠ s → c j = s ∧ i.val < j.val) → (status u ↔ status v)) :
    status (fun _ => true) ↔ status (fun _ => false) := by
  have hp := color_path c true status (allowed true) n (Nat.le_refl n)
  have hn := color_path c false status (allowed false) n (Nat.le_refl n)
  rw [corner_start, corner_meet] at hp
  rw [corner_start] at hn
  exact hp.trans hn.symm

end Trefoil
