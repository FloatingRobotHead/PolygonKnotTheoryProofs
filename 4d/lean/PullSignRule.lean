import SignedMoveSplit
import KnotRemanence.GPVChordPullGeometry
namespace KnotRemanence.GPVPositionedWord.PullRule
open ChordSplit
noncomputable section

/-- The first of the new crossings along the remote strand. -/
def firstSign (endBit chordSign : Bool) : Bool := endBit == chordSign
def secondSign (endBit chordSign : Bool) : Bool := !(firstSign endBit chordSign)

/-- Whether the two new crossings are traversed in the same order on
the second chord branch and on the remote strand. -/
def sameOrder (endBit pivotSign chordSign : Bool) : Bool :=
  pivotSign != firstSign endBit chordSign

private theorem product_bit {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    decide (0 < x*y) = (decide (0 < x) == decide (0 < y)) := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [not_lt_of_gt hx,not_lt_of_gt hy,mul_pos_of_neg_of_neg hx hy]
  · simp [not_lt_of_gt hx,hy,not_lt_of_gt (mul_neg_of_neg_of_pos hx hy)]
  · simp [hx,not_lt_of_gt hy,not_lt_of_gt (mul_neg_of_pos_of_neg hx hy)]
  · simp [hx,hy,mul_pos hx hy]

private theorem negative_bit {x : ℝ} (hx : x ≠ 0) : decide (0 < -x) = !decide (0 < x) := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [h,not_lt_of_gt h]

/-- Orient the near branch along +x and the remote strand along +y.
J is the signed determinant of the inverse planar chart and B is the
signed speed of the other chord branch along the y axis. Z is the
moving strand's signed height relative to the two main branches.
Positive rescaling of each displayed tangent is immaterial. -/
theorem signed_chart_rule {J B Z : ℝ} (hj : J ≠ 0) (hb : B ≠ 0) (hz : Z ≠ 0) :
    let endBit := decide (0 < Z)
    let pivot := decide (0 < (-Z)*J)
    let chord := decide (0 < J*B)
    firstSign endBit chord = decide (0 < Z*(J*B)/8) ∧
    secondSign endBit chord = decide (0 < -(Z*(J*B)/8)) ∧
    sameOrder endBit pivot chord = decide (0 < B) := by
  dsimp only
  have cut : decide (0 < Z*(J*B)/8) = decide (0 < Z*(J*B)) := by
    simp [div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<8)]
  have nn : Z*(J*B)/8 ≠ 0 := div_ne_zero (mul_ne_zero hz (mul_ne_zero hj hb)) (by norm_num)
  rw [negative_bit nn,cut,product_bit hz (mul_ne_zero hj hb),product_bit hj hb,
    product_bit (neg_ne_zero.mpr hz) hj,negative_bit hz]
  cases decide (0 < Z) <;> cases decide (0 < J) <;> cases decide (0 < B) <;> decide

theorem pivot_forward {W : GPVPositionedWord} (ho : W.Ordered) {a c : ℕ} {e : Bool}
    (ha : a ∈ W.arrows) (before : W.pos (a,e) < W.pos (c,false))
    (first : ∀ k, W.BadPosition k → W.pos (c,false) ≤ k) : W.forward a = true := by
  cases h : W.forward a with
  | true => rfl
  | false =>
    have bad := first _ (Or.inl ⟨a,ha,h,rfl⟩)
    have earlier : W.pos (a,false) ≤ W.pos (a,e) := by
      cases e
      · exact le_rfl
      · exact (ho.2.2 a (Or.inl ha)).le
    omega

def pairing (sg : ℕ → Bool) (a c : ℕ) (e : Bool) : Bool := sameOrder e (sg a) (sg c)

def newSigns {W : GPVPositionedWord} (m : W.FirstMove) (sg : ℕ → Bool) : Bool × Bool :=
  match m with
  | .arrow .. => (false,false)
  | .chord _ c e .. => (firstSign e (sg c),secondSign e (sg c))

/-- Both signed reducers now use prescribed bits computed from the old
state. No chart choices are arguments of this splitting equation. -/
theorem determined_split {W : GPVPositionedWord} (ho : W.Ordered) (m : W.FirstMove)
    (d : ℕ) (sg : ℕ → Bool) :
    let coeff := fun (_ : GPVPositionedWord) (a : ℕ) => if sg a then (1 : ℤ) else -1
    let chart := fun (_ : GPVPositionedWord) => pairing sg
    let signs := newSigns m sg
    stepValue d false coeff chart ⟨W,ho⟩
        (fun P => expansion P (outputSigns m W sg signs.1 signs.2)) =
      ∑ t ∈ (W.arrows.erase m.pivot).powerset,
        ((let V := W.keepArrows (insert m.pivot t)
          stepValue d true coeff chart ⟨V,keepArrows_ordered ho _⟩
            (fun P => term P (outputSigns m V sg signs.1 signs.2))) +
          term (W.keepArrows t) sg) :=
  chosen_signed_move_split ho m d sg (pairing sg) (newSigns m sg).1 (newSigns m sg).2

end
end KnotRemanence.GPVPositionedWord.PullRule
