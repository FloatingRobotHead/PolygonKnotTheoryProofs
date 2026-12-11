module

public import KnotRemanence.GPVPositionedReduction
public import KnotRemanence.GPVFirstBad

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

namespace GPVPositionedWord

abbrev ActiveLabel (W : GPVPositionedWord) := {a : ℕ // a ∈ W.arrows ∪ W.chordLabels}

/-- The signed Gauss diagram associated with a positioned word, using
its own finite label carrier. The sign assignment is separate from the
data used by the termination rank. -/
def mixed (W : GPVPositionedWord) (sign : ℕ → Bool) : MixedGauss W.ActiveLabel where
  mark a := if a.1 ∈ W.arrows then some (.arrow (W.forward a.1) (sign a.1))
    else some (.chord (sign a.1))
  before x y := decide (W.pos (x.1.1,x.2) < W.pos (y.1.1,y.2))

theorem mixed_mem_arrows (W : GPVPositionedWord) (sign : ℕ → Bool) (a : W.ActiveLabel) :
    a ∈ (W.mixed sign).arrows ↔ a.1 ∈ W.arrows := by
  rw [MixedGauss.mem_arrows]
  by_cases ha : a.1 ∈ W.arrows <;> simp [mixed,ha]

theorem mixed_mem_chords (W : GPVPositionedWord) (ho : W.Ordered)
    (sign : ℕ → Bool) (a : W.ActiveLabel) :
    a ∈ (W.mixed sign).chords ↔ a.1 ∈ W.chordLabels := by
  rw [MixedGauss.mem_chords]
  by_cases ha : a.1 ∈ W.arrows
  · simp [mixed,ha,ho.separate ha]
  · have hc := (Finset.mem_union.mp a.2).resolve_left ha
    simp [mixed,ha,hc]

theorem mixed_backward (W : GPVPositionedWord) (sign : ℕ → Bool) (a : W.ActiveLabel) :
    (W.mixed sign).BackwardArrow a ↔ a.1 ∈ W.arrows ∧ W.forward a.1 = false := by
  by_cases ha : a.1 ∈ W.arrows <;> simp [MixedGauss.BackwardArrow,mixed,ha]

/-- The scan in the reducer stops at precisely the descending mixed
diagrams, for every assignment of crossing and chord signs. -/
theorem mixed_descending_iff_terminal (W : GPVPositionedWord) (ho : W.Ordered)
    (sign : ℕ → Bool) : (W.mixed sign).Descending ↔ W.Terminal := by
  rw [MixedGauss.descending_iff_no_bad]
  constructor
  · intro h n hn
    rcases hn with ⟨b,hb,hf,_⟩ | ⟨c,hc,hcn,b,hb,e,hbe,hno⟩
    · let a : W.ActiveLabel := ⟨b,Finset.mem_union.mpr (Or.inl hb)⟩
      exact h a (Or.inl ((W.mixed_backward sign a).mpr ⟨hb,hf⟩))
    · let a : W.ActiveLabel := ⟨b,Finset.mem_union.mpr (Or.inl hb)⟩
      let k : W.ActiveLabel := ⟨c,Finset.mem_union.mpr (Or.inr hc)⟩
      refine h k (Or.inr ⟨a,e,(W.mixed_mem_arrows sign a).mpr hb,
        (W.mixed_mem_chords ho sign k).mpr hc,?_,?_⟩)
      · simpa [mixed,a,k,← hcn] using hbe
      · rintro ⟨q,hq,f,hl,hr⟩
        have hq' := (W.mixed_mem_chords ho sign q).mp hq
        exact hno _ (W.chordPosition_mem hq' f)
          ⟨by simpa [mixed,a] using hl,by simpa [mixed,a,k,hcn] using hr⟩
  · intro h k hk
    rcases hk with hb | ⟨a,e,ha,hc,hle,hn⟩
    · have ⟨hmem,hf⟩ := (W.mixed_backward sign k).mp hb
      exact h _ (Or.inl ⟨k.1,hmem,hf,rfl⟩)
    · have hc' := (W.mixed_mem_chords ho sign k).mp hc
      have ha' := (W.mixed_mem_arrows sign a).mp ha
      refine h _ (Or.inr ⟨k.1,hc',rfl,a.1,ha',e,by simpa [mixed] using hle,?_⟩)
      intro q hq hbetween
      obtain ⟨⟨b,f⟩,hb,hpos⟩ := Finset.mem_image.mp hq
      have hb' : b ∈ W.chordLabels := (Finset.mem_product.mp hb).1
      let z : W.ActiveLabel := ⟨b,Finset.mem_union.mpr (Or.inr hb')⟩
      exact hn ⟨z,(W.mixed_mem_chords ho sign z).mpr hb',f,
        by simpa [mixed,z,hpos] using hbetween.1,by simpa [mixed,z,hpos] using hbetween.2⟩

end GPVPositionedWord
end
end KnotRemanence
