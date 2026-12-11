module

public import KnotRemanence.GPVExtension
public import Mathlib.Order.RelClasses

@[expose] public section
namespace KnotRemanence

variable {D : Type*}

/-- GPV's termination counters, in priority order: remaining chord progress,
arrowheads before the next chord, and arrowtails before the next chord. -/
def descendingRank (d : ℕ) (passed heads tails : D → ℕ) (x : D) : ℕ × ℕ × ℕ :=
  (d - passed x, heads x, tails x)

def descendingEarlier (d : ℕ) (passed heads tails : D → ℕ) (x y : D) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (descendingRank d passed heads tails x) (descendingRank d passed heads tails y)

theorem descendingEarlier_wf (d : ℕ) (passed heads tails : D → ℕ) :
    WellFounded (descendingEarlier d passed heads tails) :=
  InvImage.wf (descendingRank d passed heads tails)
    (Nat.lt_wfRel.wf.prod_lex (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf))

theorem descendingEarlier_of_counters (d : ℕ) (passed heads tails : D → ℕ) {x y : D}
    (hcap : passed x ≤ d)
    (h : passed y < passed x ∨ (passed x = passed y ∧
        (heads x < heads y ∨ (heads x = heads y ∧ tails x < tails y)))) :
    descendingEarlier d passed heads tails x y := by
  unfold descendingEarlier descendingRank
  rcases h with h | ⟨hpassed,h | ⟨hheads,h⟩⟩
  · exact Prod.Lex.left _ _ (by omega)
  · rw [hpassed]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
  · rw [hpassed,hheads]
    exact Prod.Lex.right _ (Prod.Lex.right _ h)

/-- The counter check on a local move is sufficient for termination of the
recursive evaluation and the coefficient induction. -/
def DiagramReduction.ofCounters (descending : D → Prop) (step : D → List (ℤ × D))
    (d : ℕ) (passed heads tails : D → ℕ) (hcap : ∀ x, passed x ≤ d)
    (hprogress : ∀ x, ¬ descending x → ∀ t ∈ step x,
      passed x < passed t.2 ∨ (passed t.2 = passed x ∧
        (heads t.2 < heads x ∨ (heads t.2 = heads x ∧ tails t.2 < tails x)))) :
    DiagramReduction D where
  descending := descending
  step := step
  earlier := descendingEarlier d passed heads tails
  wf := descendingEarlier_wf _ _ _ _
  step_earlier x h t ht := descendingEarlier_of_counters _ _ _ _ (hcap t.2) (hprogress x h t ht)

end KnotRemanence
