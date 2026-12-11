import TerminalDiskCorners
import TerminalDiskLocalization
import RephaseDrawing
import CompleteStrandPulls
import BridgeClock
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight Progress Progress.ExteriorLayers
open Drawing Drawing.TreeClock Set Topology
noncomputable section

/-- Planar matching of the actual based terminal forests. A single smooth-ready
parametrization carries all first-visit edges and both local branches at every
marked crossing. This condition is independent of the invariant and degree. -/
def TerminalTreeMatches : Prop :=
  ∀ (X Y : Node) (D : Drawing X.1.val X.2) (E : Drawing Y.1.val Y.2),
    X.1.val.Terminal → Y.1.val.Terminal →
    (∀ i, 0 < D.shadow.visit i) → (∀ i, 0 < E.shadow.visit i) → bare X = bare Y →
    ∃ φ : X.1.val.chordLabels ≃ Y.1.val.chordLabels,
      (∀ k, X.2 k.val = Y.2 (φ k).val) ∧ ∃ C : TreeClock D E φ, ∃ P : C.Partial Finset.univ, P.Germs

private theorem reverse_type {K J : Curve} (h : SameOrientedType K J) : SameOrientedType J K := by
  obtain ⟨e,hp,H,a⟩ := h
  exact ⟨e.symm,DegreeOne.positive_inverse hp,ambientRelated_symm
    ⟨H,fun t => by simpa [Function.comp_def] using a (e.symm t)⟩⟩

/-- Returning from an interior basepoint preserves every labelled resolution. -/
theorem matches_from_interior
    (inside : ∀ (X Y : Node) (D : Drawing X.1.val X.2) (E : Drawing Y.1.val Y.2),
      X.1.val.Terminal → Y.1.val.Terminal → (∀ i, 0<D.shadow.visit i) → (∀ i, 0<E.shadow.visit i) →
      bare X = bare Y → ∃ φ : X.1.val.chordLabels ≃ Y.1.val.chordLabels,
        ∀ p q, (∀ k, p k.val=q (φ k).val) → SameOrientedType (D.corner p) (E.corner q)) :
    TerminalResolutionMatches := by
  intro X Y D E tx ty sh
  obtain ⟨D',hd,old⟩ := interior_drawing D
  obtain ⟨E',he,new⟩ := interior_drawing E
  obtain ⟨φ,w⟩ := inside X Y D' E' tx ty hd he sh
  exact ⟨φ,fun p q eq => same_trans (old p) (same_trans (w p q eq) (reverse_type (new q)))⟩

#print axioms matches_from_interior
end
end KnotRemanence.Oriented.PullValue
