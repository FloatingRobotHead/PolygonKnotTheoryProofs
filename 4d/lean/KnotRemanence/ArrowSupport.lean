module

public import KnotRemanence.Compression

/-! Counting the variables touched by at most d-1 selected additional arrows.
Actual dependence of a Gauss weight on these variables remains an input.
-/

@[expose] public section

namespace KnotRemanence

def supportUnion {r : ℕ} : List (Finset (Fin r)) → Finset (Fin r)
  | [] => ∅
  | s :: ss => s ∪ supportUnion ss

theorem supportUnion_card_le {r : ℕ} (ss : List (Finset (Fin r)))
    (h : ∀ s ∈ ss, s.card ≤ 2) : (supportUnion ss).card ≤ 2 * ss.length := by
  induction ss with
  | nil => simp [supportUnion]
  | cons s ss ih =>
    have hs := h s (by simp)
    have htail := ih (fun t ht => h t (by simp [ht]))
    have hu := Finset.card_union_le s (supportUnion ss)
    simp only [supportUnion, List.length_cons]
    omega

theorem arrow_support_bound {r d : ℕ} (hd : 1 ≤ d)
    (ss : List (Finset (Fin r))) (hcount : ss.length ≤ d - 1)
    (h : ∀ s ∈ ss, s.card ≤ 2) : (supportUnion ss).card ≤ 2 * d - 2 := by
  have := supportUnion_card_le ss h
  omega

/-- The selected Gauss subdiagram must include endpoint-order dependence in hdep. -/
def localTerm_of_arrow_support {r d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (ss : List (Finset (Fin r))) (hcount : ss.length ≤ d - 1)
    (h : ∀ s ∈ ss, s.card ≤ 2) (f : Cube r → G)
    (hdep : DependsOn f (supportUnion ss)) : LocalTerm r (2 * d - 2) G where
  eval := f
  support := supportUnion ss
  card_le := arrow_support_bound hd ss hcount h
  depends := hdep

end KnotRemanence
