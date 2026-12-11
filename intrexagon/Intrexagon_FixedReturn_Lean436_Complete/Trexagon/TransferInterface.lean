import TrexagonCompat
import Trefoil.SectionBProgress

namespace TrexagonTransfer
open Set Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
noncomputable section

noncomputable def B07SpanSupply : Prop :=
  ∀ (J : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (A : Bool → CircleMap) (inside : Bool),
    StandardBandSum S (J ∘ coord) A inside → RailNeighborhood S J →
    ∃ (W : Space ≃ₜ Space) (r : ℝ),
      (∀ e, range (A e)⊆side W r inside e) ∧ Nonempty (Span (J ∘ coord) W r)

noncomputable def B08SpanUpgrade : Prop :=
  ∀ (J : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (A : Bool → CircleMap) (inside : Bool),
    StandardBandSum S (J ∘ coord) A inside → RailNeighborhood S J →
    ∀ (W : Space ≃ₜ Space) (r : ℝ),
      (∀ e, range (A e)⊆side W r inside e) → Span (J ∘ coord) W r →
      ∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e)⊆side V q inside e) ∧
        ∃ Q : Span (J ∘ coord) V q, ∃ L : (ℝ × ℂ) →L[ℝ] ℝ,
          HasStrictFDerivAt (fun p => ‖V (J p)‖) L ((Q.arc 0).1.val,0) ∧ L≠0

theorem standardRegularSpan_of_parts (b07 : B07SpanSupply) (b08 : B08SpanUpgrade) :
    StandardRegularSpan := by
  intro J S A inside standard rails
  obtain ⟨W,r,labels,⟨P⟩⟩ := b07 J S A inside standard rails
  exact b08 J S A inside standard rails W r labels P

end
end TrexagonTransfer
