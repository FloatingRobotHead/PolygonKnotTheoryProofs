import TrexagonCompat
import FixedPLSphere

namespace TrexagonTransfer.SourceText.FixedPL
open Set Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart PlanarBand PlanarBand.Direct
noncomputable section

noncomputable def squareRim : Set Sq := {p | (p.1=0 ∨ p.1=1) ∨ (p.2=0 ∨ p.2=1)}
noncomputable def openAttaching : Set Sq := {p | (p.1=0 ∨ p.1=1) ∧ p.2≠0 ∧ p.2≠1}

theorem book_exchange (L : Bool → Set S) (b : Sq → S) (h : MiyazakiBand L b) :
    exchanged L b = ((L false ∪ L true) ∪ b '' squareRim) \ b '' openAttaching := by
  obtain ⟨_,_,_,emb,attach⟩ := h
  have inj : Function.Injective b := fun p q eq =>
    Prod.swap_injective (emb.injective (show (b ∘ Prod.swap) p.swap = (b ∘ Prod.swap) q.swap from eq))
  have side (e : Bool) (p : Sq) : b p ∈ L e ↔ p.1 = face e := attach e p.swap
  have im (D : Set Sq) (p : Sq) : b p ∈ (b ∘ Prod.swap) '' D ↔ p.swap ∈ D := by
    change (b ∘ Prod.swap) p.swap ∈ (b ∘ Prod.swap) '' D ↔ _
    exact emb.injective.mem_set_image
  ext x
  by_cases on : x ∈ range b
  · obtain ⟨p,rfl⟩ := on
    simp only [exchanged,bandSum,mem_union,mem_diff,side,im,inj.mem_set_image,
      attachEdges,otherEdges,squareRim,openAttaching,mem_setOf_eq,Prod.fst_swap,Prod.snd_swap]
    simp [face]; tauto
  · have miss (D : Set Sq) : x ∉ b '' D := fun hx => on (image_subset_range _ _ hx)
    have miss' (D : Set Sq) : x ∉ (b ∘ Prod.swap) '' D := by
      rintro ⟨y,_,rfl⟩
      exact on (mem_range_self y.swap)
    simp only [exchanged,bandSum,mem_union,mem_diff,miss,miss',not_false_eq_true,and_true,or_false]

end
end TrexagonTransfer.SourceText.FixedPL
