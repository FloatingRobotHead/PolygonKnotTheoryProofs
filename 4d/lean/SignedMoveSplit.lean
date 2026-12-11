module

public import SignedChordSplit
public import SignedBackwardArrow
@[expose] public section
namespace KnotRemanence.GPVPositionedWord.ChordSplit
open Finset
noncomputable section

/-- Signs for the outputs of a specific move. A restricted word allocates its
own names for the two new crossings in a pull. -/
def outputSigns {W : GPVPositionedWord} (m : FirstMove W) (V : GPVPositionedWord)
    (sg : ℕ → Bool) (left right : Bool) : ℕ → Bool :=
  match m with
  | .arrow a .. => BackwardSplit.changedSigns sg a
  | .chord .. => branchSigns V sg left right

/-- The local pairing can be any function of the two labels and moving
endpoint, chosen for this chart. Both reductions use that same chart. -/
theorem chosen_signed_move_split {W : GPVPositionedWord} (ho : W.Ordered) (m : FirstMove W)
    (d : ℕ) (sg : ℕ → Bool) (chart : ℕ → ℕ → Bool → Bool) (left right : Bool) :
    let coeff := fun (_ : GPVPositionedWord) (a : ℕ) => if sg a then (1 : ℤ) else -1
    let pairing := fun (_ : GPVPositionedWord) => chart
    stepValue d false coeff pairing ⟨W,ho⟩ (fun P => expansion P (outputSigns m W sg left right)) =
      ∑ t ∈ (W.arrows.erase m.pivot).powerset,
        ((let V := W.keepArrows (insert m.pivot t)
          stepValue d true coeff pairing ⟨V,keepArrows_ordered ho _⟩
            (fun P => term P (outputSigns m V sg left right))) +
          term (W.keepArrows t) sg) := by
  cases m with
  | arrow a ha hb hf =>
    exact BackwardSplit.chosen_backward_split term (fun h => term_eq_of_match h)
      d (fun _ => chart) ho sg ha hb hf
  | chord a c e ha hc hb hi hf =>
    exact actual_chord_reduction_split ho ha hc hb hi hf d _ (fun _ => chart)
      (fun _ _ => rfl) sg left right

end
end KnotRemanence.GPVPositionedWord.ChordSplit
