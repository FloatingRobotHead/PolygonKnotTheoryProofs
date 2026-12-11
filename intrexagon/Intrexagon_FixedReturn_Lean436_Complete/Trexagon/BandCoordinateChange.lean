import TrexagonCompat
import TameBandApplication

namespace TrexagonTransfer.SourceText.FixedPL
open Set Trefoil Trefoil.Tangle PlanarBand.Direct
open private sides_image from PLBandTheorem
noncomputable section

private theorem ambientUnknot_image (H : S ≃ₜ S) (K : Set S) :
    AmbientUnknot (H '' K) ↔ AmbientUnknot K := by
  constructor
  · rintro ⟨G,hG⟩
    exact ⟨H.trans G,by simpa only [image_image, Homeomorph.trans_apply] using! hG⟩
  · rintro ⟨G,hG⟩
    exact ⟨H.symm.trans G,by simpa [image_image] using! hG⟩

private theorem split_image (H : S ≃ₜ S) {L : Bool → Set S} {D : Set S}
    (h : AmbientSplitSphere D L) : AmbientSplitSphere (H '' D) (fun e => H '' L e) := by
  obtain ⟨⟨G,eq⟩,sides⟩ := h
  exact ⟨⟨H.symm.trans G,by simpa [image_image] using! eq⟩,sides_image H sides⟩

noncomputable def BandUnknotPLInput : Prop :=
  ∀ (L : Bool → Set S) (b : Sq → S), MiyazakiBand L b →
    (∃ D, AmbientSplitSphere D L) →
    AmbientUnknot (((L false ∪ L true) ∪ b '' squareRim) \ b '' openAttaching) →
    (∀ e, AmbientUnknot (L e)) ∧
      ∃ D, AmbientSplitSphere D L ∧ ∃ u : Time, 0 < u ∧ u < 1 ∧
        range b ∩ D = b '' {p : Sq | p.1 = u}

theorem bandUnknot_tame_iff_PL_input : BandUnknotTame ↔ BandUnknotPLInput := by
  constructor
  · intro h L b pl
    apply h L b
    refine ⟨Homeomorph.refl _,?_⟩
    simpa [Function.comp_def] using! pl
  · rintro h L b ⟨H,pl⟩ ⟨D,split⟩ unk
    let L' := fun e => H '' L e
    let b' := H ∘ b
    have sumEq : ((L' false ∪ L' true) ∪ b' '' squareRim) \ b' '' openAttaching =
        H '' (((L false ∪ L true) ∪ b '' squareRim) \ b '' openAttaching) := by
      simp only [L',b',Set.image_comp,image_diff H.injective,image_union]
    have unk' : AmbientUnknot (((L' false ∪ L' true) ∪ b' '' squareRim) \ b' '' openAttaching) :=
      sumEq.symm ▸ (ambientUnknot_image H _).mpr unk
    obtain ⟨components,E,es,u,lo,hi,cut⟩ := h L' b' pl ⟨_,split_image H split⟩ unk'
    have back : AmbientSplitSphere (H.symm '' E) L := by
      have result := split_image H.symm es
      simpa only [L',image_image,Homeomorph.symm_apply_apply,image_id'] using! result
    refine ⟨fun e => (ambientUnknot_image H _).mp (components e),_,back,u,lo,hi,?_⟩
    have transfer := congrArg (Set.image H.symm) cut
    simpa only [b',range_comp,Set.image_comp,image_inter H.symm.injective,
      image_image,Homeomorph.symm_apply_apply,image_id'] using! transfer

end
end TrexagonTransfer.SourceText.FixedPL
