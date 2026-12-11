import TrexagonCompat
import LoopPersistence
import SixSourceResolutions
import CyclicSourceOrder

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

noncomputable def GoodQuadSelection : Prop := ∀ (K : AnalyticKnot) (E : Event K), ¬IsUnknot (range K.curve) →
  OriginalPair E → ∃ (a l r b : ℝ) (G : GoodCut K), NonsplitQuad K a l r b ∧
    G.normal (K.curve a)=G.level ∧ G.normal (K.curve r)=G.level ∧ G.normal (K.curve b)=G.level

noncomputable def GoodHitsAccumulate : Prop :=
  ∀ (K : AnalyticKnot) (a l r b : ℝ), ¬IsUnknot (range K.curve) →
    NonsplitQuad K a l r b →
    ∃ᶠ p : Marks in 𝓝 ((a,l),(r,b)), ∃ G : GoodCut K,
      G.normal (K.curve p.1.1)=G.level ∧ G.normal (K.curve p.1.2)=G.level ∧
      G.normal (K.curve p.2.1)=G.level ∧ G.normal (K.curve p.2.2)=G.level

theorem goodQuadSelection_of_good_hits (acc : GoodHitsAccumulate) : GoodQuadSelection := by
  intro K E knotted pair
  obtain ⟨_,_,_,close⟩ := pair
  obtain ⟨a,l,r,b,_,_,_,_,quad⟩ := close 1 one_pos
  obtain ⟨p,⟨G,ha,hl,hr,hb⟩,stable⟩ :=
    ((acc K a l r b knotted quad).and_eventually
      (nearby_good_hits_are_nonsplit (nonplanar_of_knotted K knotted) quad)).exists
  exact ⟨p.1.1,p.1.2,p.2.1,p.2.2,G,stable G ha hl hr hb,ha,hr,hb⟩

noncomputable def ResolvedPiercingClassification : Prop :=
  ∀ (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r : ℝ) (P : Space) (G : GoodCut K),
    NonsplitQuad K (t 0) l r (t 5) →
    G.normal (K.curve (t 0))=G.level → G.normal (K.curve r)=G.level →
    G.normal (K.curve (t 5))=G.level →
    (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve (t 0)) (K.curve (t 5)) w) →
    ((t 2=l ∧ t 3=r ∧ CurvedPiercingAt (K.curve ∘ t)) ∨
      (t 3=l ∧ t 4=r ∧ SidePiercingAt (K.curve ∘ t) P)) →
    (∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u := Function.update t 5 (t 5+h)
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve (t 0)) (K.curve (t 5+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve (t 5)) →
    ∃ᶠ h in 𝓝 (0:ℝ), h≠0 ∧ ∃ m : Bool,
      AmbientIsotopic (range (polygonMap (K.curve ∘ Function.update t 5 (t 5+h)))) (torusTrefoil m)

theorem main_from_transfer_selection_classification (transfer : SmoothingTransfer)
    (select : GoodQuadSelection) (classify : ResolvedPiercingClassification) : MainClaim := by
  intro K knotted
  obtain ⟨E⟩ := ordinary_event K knotted
  rcases transfer K knotted E with pair|done
  · obtain ⟨a,l,r,b,G,quad,ha,hr,hb⟩ := select K E knotted pair
    obtain ⟨t,P,rfl,rfl,marks,shape,family⟩ :=
      embedded_resolutions_of_good_cut (nonplanar_of_knotted K knotted) quad G ha hr hb
    have freq := classify K t l r P G quad ha hr hb marks shape family
    obtain ⟨h,⟨nz,m,type⟩,stable⟩ := (freq.and_eventually family).exists
    obtain ⟨ordered,span,emb,_⟩ := stable nz
    exact hexagon_of_cyclic_source_order K _ ordered span emb m type
  · exact done

theorem main_from_transfer_good_hits_classification (transfer : SmoothingTransfer)
    (incidence : GoodHitsAccumulate) (classify : ResolvedPiercingClassification) : MainClaim :=
  main_from_transfer_selection_classification transfer (goodQuadSelection_of_good_hits incidence) classify

end Trefoil.OneHole.Extraction
