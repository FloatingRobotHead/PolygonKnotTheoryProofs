import TrexagonCompat
import Trefoil.Polygon

namespace Trefoil.Cone

def Pierces (a b c d e : Point) : Prop :=
  ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧
    u+v+w = 1 ∧ mix d e t = u • a + v • b + w • c

theorem negative_piercing {a b c d e : Point}
    (hd : 0 < orient a b c d) (he : orient a b c e < 0)
    (ha : orient d e b c < 0) (hb : orient d e c a < 0) (hc : orient d e a b < 0) :
    Pierces a b c d e := by
  let A := orient d e b c
  let B := orient d e c a
  let C := orient d e a b
  let D := orient a b c d
  let E := orient a b c e
  let k := E-D
  change 0 < D at hd
  change E < 0 at he
  have hk : k < 0 := sub_neg.mpr (he.trans hd)
  have hs : A+B+C = k := by simp [A,B,C,k,D,E,orient]; ring
  have moment : A • a + B • b + C • c = E • d - D • e := by
    apply Prod.ext
    · simp [A,B,C,D,E,orient]; ring
    · apply Prod.ext <;> simp [A,B,C,D,E,orient] <;> ring
  refine ⟨-D/k, ⟨div_pos_of_neg_of_neg (neg_neg_of_pos hd) hk,
    (div_lt_one_of_neg hk).mpr (by dsimp [k]; linarith)⟩,
    A/k,B/k,C/k,div_pos_of_neg_of_neg ha hk,div_pos_of_neg_of_neg hb hk,
    div_pos_of_neg_of_neg hc hk,?_,?_⟩
  · rw [← add_div, ← add_div, hs, div_self hk.ne]
  · have ce : (1+D/k) = E/k := by
      apply (eq_div_iff hk.ne).mpr
      field_simp [hk.ne]
      dsimp [k]; ring
    calc
      mix d e (-D/k) = (1+D/k) • d + (-D/k) • e := by dsimp [mix]; module
      _ = k⁻¹ • (E • d - D • e) := by
        rw [ce, smul_sub, ← mul_smul, ← mul_smul, sub_eq_add_neg, ← neg_smul]
        simp only [div_eq_mul_inv, neg_mul, mul_comm]
      _ = (A/k) • a + (B/k) • b + (C/k) • c := by
        rw [← moment, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul]
        simp only [div_eq_mul_inv, mul_comm]

theorem misses_of_opposed_minors {a b c d e : Point}
    (h : orient d e b c * orient d e a b < 0) : ¬ Pierces a b c d e := by
  rintro ⟨t,_,u,v,w,hu,_,hw,hs,meet⟩
  have hv : v = 1-u-w := by linarith
  have zero : orient d e b (mix d e t) = 0 := by simp [orient,mix]; ring
  have linear : orient d e b (u • a + v • b + w • c) =
      -u * orient d e a b + w * orient d e b c := by rw [hv]; simp [orient]; ring
  rw [meet,linear] at zero
  rcases mul_neg_iff.mp h with h | h
  · linarith only [mul_pos hw h.1, mul_pos_of_neg_of_neg (neg_neg_of_pos hu) h.2, zero]
  · linarith only [mul_neg_of_pos_of_neg hw h.1, mul_neg_of_neg_of_pos (neg_neg_of_pos hu) h.2, zero]

private theorem perm0 (a b c d : Point) : orient b a c d = -(orient a b c d) := by simp [orient]; ring
private theorem swap0Pos {a b c d : Point} (h : 0 < orient a b c d) :
    orient b a c d < 0 := by rw [perm0]; linarith

private theorem swap0Neg {a b c d : Point} (h : orient a b c d < 0) :
    0 < orient b a c d := by rw [perm0]; linarith

private theorem perm1 (a b c d : Point) : orient a c b d = -(orient a b c d) := by simp [orient]; ring
private theorem swap1Pos {a b c d : Point} (h : 0 < orient a b c d) :
    orient a c b d < 0 := by rw [perm1]; linarith

private theorem swap1Neg {a b c d : Point} (h : orient a b c d < 0) :
    0 < orient a c b d := by rw [perm1]; linarith

private theorem perm2 (a b c d : Point) : orient a b d c = -(orient a b c d) := by simp [orient]; ring
private theorem swap2Pos {a b c d : Point} (h : 0 < orient a b c d) :
    orient a b d c < 0 := by rw [perm2]; linarith

private theorem swap2Neg {a b c d : Point} (h : orient a b c d < 0) :
    0 < orient a b d c := by rw [perm2]; linarith

def OneNegative (v : Fin 6 → Point) (a b c d e f : Fin 6) : Prop :=
  (Pierces (v a) (v b) (v c) (v d) (v e) ∧ orient (v a) (v b) (v c) (v e) <
    orient (v a) (v b) (v c) (v d) ∧ ¬ Pierces (v a) (v b) (v c) (v e) (v f)) ∨
  (Pierces (v a) (v b) (v c) (v e) (v f) ∧ orient (v a) (v b) (v c) (v f) <
    orient (v a) (v b) (v c) (v e) ∧ ¬ Pierces (v a) (v b) (v c) (v d) (v e))

def ThreeNegative (v : Fin 6 → Point) : Prop :=
  OneNegative v 0 1 2 3 4 5 ∧ OneNegative v 2 3 4 5 0 1 ∧ OneNegative v 4 5 0 1 2 3

theorem outer₁_piercings {b : ℝ} (hb : b ∈ Set.Ioo 0 2) : ThreeNegative (outer₁ b) := by
  refine ⟨?_, ?_, ?_⟩
  · right
    refine ⟨negative_piercing
      (outer₁_0124 hb)
      (outer₁_0125 hb)
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₁_1245 hb)))))
      (swap2Pos (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₁_0245 hb))))))
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₁_0145 hb))))),
      lt_trans (outer₁_0125 hb) (outer₁_0124 hb), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_pos_of_neg (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₁_1234 hb))))) (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₁_0134 hb)))))
  · right
    refine ⟨negative_piercing
      (swap2Neg (swap1Pos (swap0Neg (outer₁_0234 hb))))
      (swap2Pos (swap1Neg (swap0Pos (outer₁_1234 hb))))
      (outer₁_0134 hb)
      (swap2Pos (outer₁_0124 hb))
      (outer₁_0123 hb),
      lt_trans (swap2Pos (swap1Neg (swap0Pos (outer₁_1234 hb)))) (swap2Neg (swap1Pos (swap0Neg (outer₁_0234 hb)))), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_pos_of_neg (swap0Neg (swap1Pos (swap2Neg (outer₁_0345 hb)))) (swap0Pos (swap1Neg (swap2Pos (outer₁_0235 hb))))
  · right
    refine ⟨negative_piercing
      (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₁_0245 hb)))))
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₁_0345 hb)))))
      (swap2Pos (swap1Neg (swap0Pos (outer₁_0235 hb))))
      (swap1Pos (swap0Neg (outer₁_0234 hb)))
      (outer₁_2345 hb),
      lt_trans (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₁_0345 hb))))) (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₁_0245 hb))))), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_pos_of_neg (swap2Neg (swap1Pos (swap0Neg (outer₁_0125 hb)))) (outer₁_1245 hb)

theorem outer₂_piercings {b : ℝ} (hb : b ∈ Set.Ioo 0 2) : ThreeNegative (outer₂ b) := by
  refine ⟨?_, ?_, ?_⟩
  · left
    refine ⟨negative_piercing
      (outer₂_0123 hb)
      (outer₂_0124 hb)
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₂_1234 hb)))))
      (swap2Pos (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₂_0234 hb))))))
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₂_0134 hb))))),
      lt_trans (outer₂_0124 hb) (outer₂_0123 hb), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_neg_of_pos (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₂_1245 hb))))) (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₂_0145 hb)))))
  · left
    refine ⟨negative_piercing
      (outer₂_2345 hb)
      (swap2Pos (swap1Neg (swap0Pos (outer₂_0234 hb))))
      (swap0Pos (swap1Neg (swap2Pos (outer₂_0345 hb))))
      (swap2Pos (swap0Neg (swap1Pos (swap2Neg (outer₂_0245 hb)))))
      (swap0Pos (swap1Neg (swap2Pos (outer₂_0235 hb)))),
      lt_trans (swap2Pos (swap1Neg (swap0Pos (outer₂_0234 hb)))) (outer₂_2345 hb), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_neg_of_pos (outer₂_0134 hb) (outer₂_0123 hb)
  · left
    refine ⟨negative_piercing
      (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₂_0145 hb)))))
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₂_0245 hb)))))
      (swap2Pos (swap1Neg (swap0Pos (outer₂_0125 hb))))
      (swap1Pos (swap0Neg (outer₂_0124 hb)))
      (outer₂_1245 hb),
      lt_trans (swap1Pos (swap2Neg (swap0Pos (swap1Neg (outer₂_0245 hb))))) (swap1Neg (swap2Pos (swap0Neg (swap1Pos (outer₂_0145 hb))))), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_neg_of_pos (swap2Pos (swap1Neg (swap0Pos (outer₂_0235 hb)))) (outer₂_2345 hb)

theorem inner_piercings {b : ℝ} (hb : b ∈ Set.Ioo 0 2) : ThreeNegative (inner b) := by
  refine ⟨?_, ?_, ?_⟩
  · right
    refine ⟨negative_piercing
      (inner_0124 hb)
      (inner_0125 hb)
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (inner_1245 hb)))))
      (swap2Pos (swap1Neg (swap2Pos (swap0Neg (swap1Pos (inner_0245 hb))))))
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (inner_0145 hb))))),
      lt_trans (inner_0125 hb) (inner_0124 hb), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_pos_of_neg (swap1Neg (swap2Pos (swap0Neg (swap1Pos (inner_1234 hb))))) (swap1Pos (swap2Neg (swap0Pos (swap1Neg (inner_0134 hb)))))
  · right
    refine ⟨negative_piercing
      (swap2Neg (swap1Pos (swap0Neg (inner_0234 hb))))
      (swap2Pos (swap1Neg (swap0Pos (inner_1234 hb))))
      (inner_0134 hb)
      (swap2Pos (inner_0124 hb))
      (inner_0123 hb),
      lt_trans (swap2Pos (swap1Neg (swap0Pos (inner_1234 hb)))) (swap2Neg (swap1Pos (swap0Neg (inner_0234 hb)))), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_pos_of_neg (swap0Neg (swap1Pos (swap2Neg (inner_0345 hb)))) (swap0Pos (swap1Neg (swap2Pos (inner_0235 hb))))
  · right
    refine ⟨negative_piercing
      (swap1Neg (swap2Pos (swap0Neg (swap1Pos (inner_0245 hb)))))
      (swap1Pos (swap2Neg (swap0Pos (swap1Neg (inner_0345 hb)))))
      (swap2Pos (swap1Neg (swap0Pos (inner_0235 hb))))
      (swap1Pos (swap0Neg (inner_0234 hb)))
      (inner_2345 hb),
      lt_trans (swap1Pos (swap2Neg (swap0Pos (swap1Neg (inner_0345 hb))))) (swap1Neg (swap2Pos (swap0Neg (swap1Pos (inner_0245 hb))))), misses_of_opposed_minors ?_⟩
    exact mul_neg_of_pos_of_neg (swap2Neg (swap1Pos (swap0Neg (inner_0125 hb)))) (inner_1245 hb)

end Trefoil.Cone
