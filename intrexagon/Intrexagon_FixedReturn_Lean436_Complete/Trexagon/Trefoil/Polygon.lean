import TrexagonCompat
import Trefoil.Cone
import Trefoil.Statement

namespace Trefoil.Cone

def mix (a b : Point) (t : ℝ) : Point := a + t • (b-a)

theorem flat_of_meeting {a b c d : Point} {s t : ℝ} (meet : mix a b s = mix c d t) :
    orient a b c d = 0 := by
  let w := d-c
  have hc : c = mix a b s - t • w := by rw [meet]; dsimp [mix,w]; abel
  have hd : d = (mix a b s - t • w) + w := by rw [← hc]; dsimp [w]; abel
  conv_lhs => arg 3; rw [hc]
  conv_lhs => arg 4; rw [hd]
  generalize w = v
  simp [orient,mix,Prod.mk_add_mk,Prod.mk_sub_mk]
  ring

theorem mix_injective {a b : Point} (h : a ≠ b) : Function.Injective (mix a b) := by
  intro s t he
  have hz : (s-t) • (b-a) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (show a+s • (b-a) = a+t • (b-a) from he)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h.symm))

theorem no_adjacent_meeting {a b c d : Point} (vol : orient a b c d ≠ 0)
    {s t : ℝ} (hs : s < 1) : mix a b s ≠ mix b c t := by
  intro he
  have hf : orient a b d (mix a b s) = 0 := by simp [orient,mix]; ring
  rw [he] at hf
  have relation : orient a b d (mix b c t) = -t * orient a b c d := by
    simp [orient,mix]; ring
  rw [relation] at hf
  have ht : t = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right vol)
  have hab : a ≠ b := by rintro rfl; exact vol (by simp [orient])
  have endpt : mix a b s = mix a b 1 := by simpa [mix, ht] using! he
  exact hs.ne (mix_injective hab endpt)

def toSpace (p : Point) : Space := !₂[p.1,p.2.1,p.2.2]

theorem mix_of_edge_eq {a b c d : Point} {s t : ℝ}
    (h : edge (toSpace a) (toSpace b) s = edge (toSpace c) (toSpace d) t) :
    mix a b s = mix c d t := by
  have hx := congrArg (fun z : Space => z 0) h
  have hy := congrArg (fun z : Space => z 1) h
  have hz := congrArg (fun z : Space => z 2) h
  change (1-s)*a.1 + s*b.1 = (1-t)*c.1 + t*d.1 at hx
  change (1-s)*a.2.1 + s*b.2.1 = (1-t)*c.2.1 + t*d.2.1 at hy
  change (1-s)*a.2.2 + s*b.2.2 = (1-t)*c.2.2 + t*d.2.2 at hz
  apply Prod.ext
  · change a.1 + s*(b.1-a.1) = c.1 + t*(d.1-c.1)
    linarith only [hx]
  · apply Prod.ext
    · change a.2.1 + s*(b.2.1-a.2.1) = c.2.1 + t*(d.2.1-c.2.1)
      linarith only [hy]
    · change a.2.2 + s*(b.2.2-a.2.2) = c.2.2 + t*(d.2.2-c.2.2)
      linarith only [hz]

theorem polygon_embedded (v : Fin 6 → Point)
    (adj : ∀ i : Fin 6, ∃ j : Fin 6, orient (v i) (v (i+1)) (v (i+1+1)) (v j) ≠ 0)
    (apart : ∀ i j : Fin 6, i < j → j ≠ i+1 → i ≠ j+1 →
      orient (v i) (v (i+1)) (v j) (v (j+1)) ≠ 0) :
    Function.Injective (polygonMap (toSpace ∘ v)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have meet := mix_of_edge_eq eq
  by_cases h : i = j
  · subst j
    obtain ⟨k, hk⟩ := adj i
    have hv : v i ≠ v (i+1) := by
      intro he
      exact hk (by rw [he]; simp [orient])
    have hst : s.val = t.val := mix_injective hv meet
    exact Prod.ext rfl (Subtype.ext hst)
  exfalso
  by_cases hj : j = i+1
  · subst j
    obtain ⟨_,ha⟩ := adj i
    exact no_adjacent_meeting ha s.property.2 meet
  by_cases hi : i = j+1
  · subst i
    obtain ⟨_,ha⟩ := adj j
    exact no_adjacent_meeting ha t.property.2 meet.symm
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact apart i j hlt hj hi (flat_of_meeting meet)
  · exact apart j i hgt hi hj (flat_of_meeting meet.symm)

private theorem rotate {a b c d : Point} (h : orient a b c d ≠ 0) : orient b c d a ≠ 0 := by
  have he : orient b c d a = -(orient a b c d) := by simp [orient]; ring
  rwa [he, neg_ne_zero]

structure GeneralPosition (v : Fin 6 → Point) : Prop where
  h0123 : orient (v 0) (v 1) (v 2) (v 3) ≠ 0
  h0124 : orient (v 0) (v 1) (v 2) (v 4) ≠ 0
  h0125 : orient (v 0) (v 1) (v 2) (v 5) ≠ 0
  h0134 : orient (v 0) (v 1) (v 3) (v 4) ≠ 0
  h0135 : orient (v 0) (v 1) (v 3) (v 5) ≠ 0
  h0145 : orient (v 0) (v 1) (v 4) (v 5) ≠ 0
  h0234 : orient (v 0) (v 2) (v 3) (v 4) ≠ 0
  h0235 : orient (v 0) (v 2) (v 3) (v 5) ≠ 0
  h0245 : orient (v 0) (v 2) (v 4) (v 5) ≠ 0
  h0345 : orient (v 0) (v 3) (v 4) (v 5) ≠ 0
  h1234 : orient (v 1) (v 2) (v 3) (v 4) ≠ 0
  h1235 : orient (v 1) (v 2) (v 3) (v 5) ≠ 0
  h1245 : orient (v 1) (v 2) (v 4) (v 5) ≠ 0
  h1345 : orient (v 1) (v 3) (v 4) (v 5) ≠ 0
  h2345 : orient (v 2) (v 3) (v 4) (v 5) ≠ 0

theorem GeneralPosition.embedded {v : Fin 6 → Point} (h : GeneralPosition v) :
    Function.Injective (polygonMap (toSpace ∘ v)) := by
  apply polygon_embedded
  · intro i
    fin_cases i
    · exact ⟨3, h.h0123⟩
    · exact ⟨4, h.h1234⟩
    · exact ⟨5, h.h2345⟩
    · exact ⟨0, (rotate h.h0345)⟩
    · exact ⟨1, (rotate (rotate h.h0145))⟩
    · exact ⟨2, (rotate (rotate (rotate h.h0125)))⟩
  · intro i j lt n₁ n₂
    fin_cases i <;> fin_cases j <;> first
    | exact absurd lt (by decide)
    | exact (n₁ (by decide)).elim
    | exact (n₂ (by decide)).elim
    | exact h.h0123
    | exact h.h0134
    | exact h.h0145
    | exact h.h1234
    | exact h.h1245
    | exact (rotate h.h0125)
    | exact h.h2345
    | exact (rotate h.h0235)
    | exact (rotate h.h0345)

theorem outer₁_generalPosition {b : ℝ} (hb : b ∈ Set.Ioo 0 2) : GeneralPosition (outer₁ b) :=
  ⟨(outer₁_0123 hb).ne,
   (outer₁_0124 hb).ne',
   (outer₁_0125 hb).ne,
   (outer₁_0134 hb).ne,
   (outer₁_0135 hb).ne',
   (outer₁_0145 hb).ne,
   (outer₁_0234 hb).ne,
   (outer₁_0235 hb).ne',
   (outer₁_0245 hb).ne',
   (outer₁_0345 hb).ne,
   (outer₁_1234 hb).ne',
   (outer₁_1235 hb).ne,
   (outer₁_1245 hb).ne,
   (outer₁_1345 hb).ne',
   (outer₁_2345 hb).ne⟩

theorem outer₂_generalPosition {b : ℝ} (hb : b ∈ Set.Ioo 0 2) : GeneralPosition (outer₂ b) :=
  ⟨(outer₂_0123 hb).ne',
   (outer₂_0124 hb).ne,
   (outer₂_0125 hb).ne',
   (outer₂_0134 hb).ne,
   (outer₂_0135 hb).ne,
   (outer₂_0145 hb).ne',
   (outer₂_0234 hb).ne',
   (outer₂_0235 hb).ne',
   (outer₂_0245 hb).ne,
   (outer₂_0345 hb).ne',
   (outer₂_1234 hb).ne,
   (outer₂_1235 hb).ne',
   (outer₂_1245 hb).ne,
   (outer₂_1345 hb).ne,
   (outer₂_2345 hb).ne'⟩

theorem inner_generalPosition {b : ℝ} (hb : b ∈ Set.Ioo 0 2) : GeneralPosition (inner b) :=
  ⟨(inner_0123 hb).ne,
   (inner_0124 hb).ne',
   (inner_0125 hb).ne,
   (inner_0134 hb).ne,
   (inner_0135 hb).ne',
   (inner_0145 hb).ne,
   (inner_0234 hb).ne,
   (inner_0235 hb).ne',
   (inner_0245 hb).ne',
   (inner_0345 hb).ne,
   (inner_1234 hb).ne',
   (inner_1235 hb).ne,
   (inner_1245 hb).ne,
   (inner_1345 hb).ne',
   (inner_2345 hb).ne⟩

theorem cone_polygons_embedded {b : ℝ} (hb : b ∈ Set.Ioo 0 2) :
    Function.Injective (polygonMap (toSpace ∘ outer₁ b)) ∧
    Function.Injective (polygonMap (toSpace ∘ outer₂ b)) ∧
    Function.Injective (polygonMap (toSpace ∘ inner b)) :=
  ⟨(outer₁_generalPosition hb).embedded,
   (outer₂_generalPosition hb).embedded, (inner_generalPosition hb).embedded⟩

end Trefoil.Cone
