import IntrinsicChildren
import KnotRemanence.GPVTerminalTable
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.BackwardSplit
noncomputable section
open Classical

/-- A supplier for chunk 6. Only nonterminal steps request geometry. -/
abbrev ActualMoves := ∀ (X : Physical) (m : X.word.val.FirstMove), MoveGeometry X.drawing m

private theorem physical_member {d : ℕ} {X : Physical} {m : X.word.val.FirstMove}
    (C : MoveGeometry X.drawing m) {b : ℤ × Physical} (hb : b ∈ physicalStep d X m C) :
    (b.1,b.2.word) ∈ (reduction d false (fun _ => crossingCoeff X.signs)
      (fun _ => PullRule.pairing X.signs)).step X.word := by
  have hm := List.mem_map_of_mem (f := fun x : ℤ × Physical => (x.1,x.2.word.val)) hb
  rw [physical_projection] at hm
  obtain ⟨⟨k,Y⟩,mem,eq⟩ := List.mem_map.mp hm
  have h₁ : k = b.1 := congrArg Prod.fst eq
  have h₂ : Y = b.2.word := Subtype.ext (congrArg Prod.snd eq)
  simpa only [h₁,h₂] using mem

/-- The terminal branch is the identity as required by the released
recursive extension theorem. The rank is the original GPV gap rank. -/
def physicalReduction (d : ℕ) (supply : ActualMoves) : DiagramReduction Physical where
  descending X := X.word.val.Terminal
  step X := if h : X.word.val.Terminal then [(1,X)] else
    let m := Classical.choice (X.word.val.exists_firstMove h)
    physicalStep d X m (supply X m)
  earlier U V := GPVGapWord.Earlier d U.word.val.gaps V.word.val.gaps
  wf := InvImage.wf (fun X : Physical => X.word.val.gaps) (GPVGapWord.earlier_wf d)
  step_earlier X hn b hb := by
    rw [dite_eq_right hn] at hb
    exact (reduction d false (fun _ => crossingCoeff X.signs) (fun _ => PullRule.pairing X.signs)).step_earlier
      X.word hn (b.1,b.2.word) (physical_member _ hb)

/-- Feed the actual centered invariant to the published recursive extension.
This instantiates its branch-closure and value-preservation hypotheses. The
only requirement on a terminal table is that it agree at terminal inputs. -/
theorem recursive_agreement {G : Type*} [AddCommGroup G] {d : ℕ} (supply : ActualMoves)
    (v : Curve → G) (inv : Invariant v) (ord : HasOrder (system d) v)
    (table : Physical → G)
    (terminal : ∀ X, X.word.val.chordLabels.card ≤ d → X.word.val.Terminal → table X = X.eval v)
    (X : Physical) (budget : X.word.val.chordLabels.card ≤ d) :
    (physicalReduction d supply).extend table X = X.eval v := by
  apply (physicalReduction d supply).extend_agrees_on_real
    (fun Z => Z.word.val.chordLabels.card ≤ d) (Physical.eval v) table _ _ terminal X budget
  · intro Y cap hn b hb
    change ¬Y.word.val.Terminal at hn
    change b ∈ (if h : Y.word.val.Terminal then _ else _) at hb
    rw [dite_eq_right hn] at hb
    exact (reduction_step_preserves_degree_and_budget d false (fun _ => crossingCoeff Y.signs)
      (fun _ => PullRule.pairing Y.signs) Y.word cap _ (physical_member _ hb)).2
  · intro Y cap
    by_cases ht : Y.word.val.Terminal
    · simp [DiagramReduction.evalStep,physicalReduction,ht]
    · change (( (if h : Y.word.val.Terminal then _ else _) : List (ℤ × Physical)).map _).sum = _
      rw [dite_eq_right ht]
      exact physical_eval v inv ord Y cap _ _

end
end KnotRemanence.Oriented.PullValue
