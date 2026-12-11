import TrexagonCompat
import PhysicalBandNarrow
import AlternateWallSurgery

namespace Trefoil.Tangle
open Set
open scoped Topology
noncomputable section

noncomputable def bandOutside (B : Time × Time → Space) (K : Set Space) : Set Space := K \ range B

theorem bandKnot_bandOutside (B : Time × Time → Space) (K : Set Space)
    (trace : ∀ p, B p∈K ↔ p.2=0 ∨ p.2=1) :
    bandKnot (bandOutside B K) B=K := by
  ext x
  constructor
  · rintro ((outside|⟨z,rfl⟩)|⟨z,rfl⟩)
    · exact outside.1
    · exact (trace (z,0)).2 (Or.inl rfl)
    · exact (trace (z,1)).2 (Or.inr rfl)
  · intro hx
    by_cases inside : x∈range B
    · obtain ⟨⟨z,u⟩,rfl⟩ := inside
      rcases (trace (z,u)).1 hx with rfl|rfl
      · exact Or.inl (Or.inr ⟨z,rfl⟩)
      · exact Or.inr ⟨z,rfl⟩
    · exact Or.inl (Or.inl ⟨hx,inside⟩)

theorem bandCaps_eq_image (B : Time × Time → Space) :
    bandCaps B=B '' {p | p.1=0 ∨ p.1=1} := by
  ext x
  constructor
  · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
    · exact ⟨(0,u),Or.inl rfl,rfl⟩
    · exact ⟨(1,u),Or.inr rfl,rfl⟩
  · rintro ⟨⟨z,u⟩,hz,rfl⟩
    rcases hz with rfl|rfl
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨u,rfl⟩

theorem bandSmoothed_bandOutside (B : Time × Time → Space) (K : Set Space) :
    bandSmoothed (bandOutside B K) B=bandSmoothing B K := by
  rw [bandSmoothed,bandCaps_eq_image]
  rfl

theorem narrowBand_surgery_unchanged (B : Time × Time → Space)
    (injective : Function.Injective B) (K : Set Space) (q : Time) :
    bandSmoothing (narrowBand B q)
      (bandKnot (bandOutside B K∪lowerBandCaps B q) (narrowBand B q))=
        bandSmoothing B K := by
  have subrange : range (narrowBand B q)⊆range B := by
    rintro _ ⟨p,rfl⟩
    exact ⟨(p.1,raisedWidth q p.2),rfl⟩
  have capsSub : bandCaps (narrowBand B q)⊆bandCaps B := by
    rintro x (⟨u,rfl⟩|⟨u,rfl⟩)
    · exact Or.inl ⟨raisedWidth q u,rfl⟩
    · exact Or.inr ⟨raisedWidth q u,rfl⟩
  have lowerSub : lowerBandCaps B q⊆bandCaps B := by
    rintro x (⟨u,_,rfl⟩|⟨u,_,rfl⟩)
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨u,rfl⟩
  rw [bandSmoothing,←bandCaps_eq_image,bandSmoothing,←bandCaps_eq_image]
  ext x
  constructor
  · rintro (⟨((exterior|⟨z,rfl⟩)|⟨z,rfl⟩),outside⟩|cap)
    · rcases exterior with original|lower
      · exact Or.inl original
      · exact Or.inr (lowerSub lower)
    · exact (outside ⟨(z,0),rfl⟩).elim
    · exact (outside ⟨(z,1),rfl⟩).elim
    · exact Or.inr (capsSub cap)
  · rintro (outside|cap)
    · exact Or.inl ⟨Or.inl (Or.inl (Or.inl outside)),fun hit => outside.2 (subrange hit)⟩
    · have choose (z u : Time) (endpt : z=0 ∨ z=1) :
          B (z,u)∈(bandKnot (bandOutside B K∪lowerBandCaps B q) (narrowBand B q) \
            range (narrowBand B q)) ∪ bandCaps (narrowBand B q) := by
        by_cases high : q≤u
        · have hit : u∈range (raisedWidth q) := by
            rw [raisedWidth_range]
            exact ⟨high,u.property.2⟩
          obtain ⟨v,hv⟩ := hit
          right
          rcases endpt with rfl|rfl
          · exact Or.inl ⟨v,by change B (0,raisedWidth q v)=_; rw [hv]⟩
          · exact Or.inr ⟨v,by change B (1,raisedWidth q v)=_; rw [hv]⟩
        · left
          have low : u≤q := le_of_lt (lt_of_not_ge high)
          have lower : B (z,u)∈lowerBandCaps B q := by
            rcases endpt with rfl|rfl
            · exact Or.inl ⟨u,⟨u.property.1,low⟩,rfl⟩
            · exact Or.inr ⟨u,⟨u.property.1,low⟩,rfl⟩
          refine ⟨Or.inl (Or.inl (Or.inr lower)),?_⟩
          rintro ⟨⟨w,v⟩,same⟩
          have eq : raisedWidth q v=u := congrArg Prod.snd (injective same)
          have whole : raisedWidth q v∈Icc q 1 := by
            rw [←raisedWidth_range]
            exact ⟨v,rfl⟩
          have bound : q≤raisedWidth q v := whole.1
          exact high (eq ▸ bound)
      rcases cap with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact choose 0 u (Or.inl rfl)
      · exact choose 1 u (Or.inr rfl)

end
end Trefoil.Tangle
