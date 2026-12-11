module

public import KnotRemanence.GPVFirstBad
public import Mathlib.Order.RelClasses

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

variable {A : Type*} [DecidableEq A] [Fintype A]

def MixedGauss.backwardSet (D : MixedGauss A) : Finset A := by
  classical
  exact univ.filter D.BackwardArrow

theorem MixedGauss.mem_backwardSet (D : MixedGauss A) (a : A) :
    a ∈ D.backwardSet ↔ D.BackwardArrow a := by
  classical
  simp [MixedGauss.backwardSet]

theorem MixedGauss.backwardSet_flip (D : MixedGauss A) (a : A) (h : D.BackwardArrow a) :
    (D.flip a).backwardSet = D.backwardSet.erase a := by
  ext i
  rw [MixedGauss.mem_backwardSet,Finset.mem_erase,MixedGauss.mem_backwardSet]
  by_cases hi : i = a
  · subst i
    obtain ⟨s,hs⟩ := h
    simp [MixedGauss.BackwardArrow,MixedGauss.flip,MixedGauss.setMark,GaussMark.flip,hs]
  · simp [MixedGauss.BackwardArrow,MixedGauss.flip,MixedGauss.setMark,Function.update_of_ne hi,hi]

theorem MixedGauss.flip_decreases_backward (D : MixedGauss A) (a : A) (h : D.BackwardArrow a) :
    (D.flip a).backwardSet.card < D.backwardSet.card := by
  have ha := (D.mem_backwardSet a).mpr h
  rw [D.backwardSet_flip a h,Finset.card_erase_of_mem ha]
  have hpos := Finset.card_pos.mpr ⟨a,ha⟩
  omega

/-- Chord budget first, then backward arrows. Both outputs of a bounded
bad-arrow move strictly descend, including a flip entirely between chords. -/
def arrowReductionEarlier (d : ℕ) (D E : MixedGauss A) : Prop :=
  Prod.Lex (· < ·) (· < ·)
    (d-D.chords.card,D.backwardSet.card) (d-E.chords.card,E.backwardSet.card)

theorem arrowReductionEarlier_wf (d : ℕ) :
    WellFounded (arrowReductionEarlier (A := A) d) :=
  InvImage.wf (fun D : MixedGauss A => (d-D.chords.card,D.backwardSet.card))
    (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf)

theorem MixedGauss.arrowReduction_flip (d : ℕ) (D : MixedGauss A) (a : A)
    (h : D.BackwardArrow a) : arrowReductionEarlier d (D.flip a) D := by
  unfold arrowReductionEarlier
  rw [D.chords_flip]
  exact Prod.Lex.right _ (D.flip_decreases_backward a h)

theorem MixedGauss.arrowReduction_singularize (d : ℕ) (D : MixedGauss A) (a : A)
    (h : D.BackwardArrow a) (hc : D.chords.card < d) :
    arrowReductionEarlier d (D.singularize a) D := by
  obtain ⟨s,hs⟩ := h
  have hna : a ∉ D.chords := by simp [MixedGauss.mem_chords,hs]
  unfold arrowReductionEarlier
  rw [D.chords_singularize a hs,Finset.card_insert_of_notMem hna]
  exact Prod.Lex.left _ _ (by omega)

end
end KnotRemanence
