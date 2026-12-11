module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Explicit independent selections on paths and the sharp threshold of this count. -/

@[expose] public section

namespace KnotRemanence

def evenPositions (length : ℕ) : Finset ℕ :=
  (Finset.range ((length + 1) / 2)).image (fun i => 2 * i)

theorem evenPositions_card (length : ℕ) :
    (evenPositions length).card = (length + 1) / 2 := by
  rw [evenPositions, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    change 2 * a = 2 * b at hab
    omega

theorem evenPositions_valid {length i : ℕ} (hi : i ∈ evenPositions length) :
    i < length := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have := Finset.mem_range.mp hj
  omega

theorem evenPositions_nonadjacent {length i j : ℕ}
    (hi : i ∈ evenPositions length) (hj : j ∈ evenPositions length) : i + 1 ≠ j := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
  omega

theorem two_path_count (a b n d : ℕ) (hd : 1 ≤ d)
    (hsize : a + b + 4 = n) (hn : 4 * d + 1 ≤ n) :
    2 * d - 1 ≤ (a + 1) / 2 + (b + 1) / 2 := by omega

theorem two_path_deletions_leave_four (a b n : ℕ) (hsize : a + b + 4 = n) :
    4 ≤ n - ((a + 1) / 2 + (b + 1) / 2) := by omega

theorem cancellation_threshold (d r : ℕ) (hd : 1 ≤ d) (hr : 2 * d - 1 ≤ r) :
    2 * d - 2 < r := by omega

/-- At n=4d, the residual paths can supply only 2d-2 choices. -/
theorem even_path_boundary (a b d : ℕ) (hd : 1 ≤ d)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hsize : a + b + 4 = 4 * d) :
    (a + 1) / 2 + (b + 1) / 2 = 2 * d - 2 := by omega

theorem boundary_example (d : ℕ) (hd : 1 ≤ d) :
    (0 + 1) / 2 + ((4 * d - 4) + 1) / 2 = 2 * d - 2 := by omega

end KnotRemanence
