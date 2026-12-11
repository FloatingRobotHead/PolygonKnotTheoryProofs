module

public import SignedBackwardArrow
public import KnotRemanence.SingularResolutionValue
@[expose] public section
namespace KnotRemanence.GPVPositionedWord.BackwardSplit

open Finset
noncomputable section

variable {A G K S : Type*} [AddCommGroup G]

/-- The fixed parent carrier is legitimate for an arrow change: neither
child introduces a label. Labels absent from an arbitrary test word have
no mark. Both visits keep the word's actual positions. -/
def readOn (base W : GPVPositionedWord) (sg : ℕ → Bool) : MixedGauss base.ActiveLabel where
  mark i := if i.val ∈ W.arrows then some (.arrow (W.forward i.val) (sg i.val))
    else if i.val ∈ W.chordLabels then some (.chord (sg i.val)) else none
  before i j := decide (W.pos (i.1.val,i.2) < W.pos (j.1.val,j.2))

private theorem readOn_mark (base W : GPVPositionedWord) (sg : ℕ → Bool)
    (i : base.ActiveLabel) (j : W.ActiveLabel) (h : j.val = i.val) :
    (readOn base W sg).mark i = (W.mixed sg).mark j := by
  have hi : i.val ∈ W.arrows ∨ i.val ∈ W.chordLabels := by
    simpa only [h] using (Finset.mem_union.mp j.property)
  by_cases ha : i.val ∈ W.arrows
  · simp [readOn,mixed,h,ha]
  · simp [readOn,mixed,h,ha,hi.resolve_left ha]

theorem readOn_self (W : GPVPositionedWord) (sg : ℕ → Bool) :
    readOn W W sg = W.mixed sg := by
  ext : 1
  · exact funext (fun i => readOn_mark W W sg i i rfl)
  · rfl

abbrev pivotLabel (W : GPVPositionedWord) {a : ℕ} (ha : a ∈ W.arrows) : W.ActiveLabel :=
  ⟨a,Finset.mem_union_left _ ha⟩

theorem readOn_reverse (W : GPVPositionedWord) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (hb : W.forward a = false) :
    readOn W (W.reverse a) (changedSigns sg a) = (W.mixed sg).flip (pivotLabel W ha) := by
  ext : 1
  · exact funext (fun i => (readOn_mark W (W.reverse a) (changedSigns sg a) i i rfl).trans (reverse_mark W sg ha hb i))
  · rfl

theorem readOn_singularize (W : GPVPositionedWord) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (hb : W.forward a = false) :
    readOn W (W.singularize a) (changedSigns sg a) = (W.mixed sg).singularize (pivotLabel W ha) := by
  ext : 1
  · exact funext (fun i => (readOn_mark W _ _ i (singularLabels W ha i) rfl).trans
      (singular_mark W sg ha hb i))
  · rfl

def resolveAll [Fintype A] [DecidableEq A] (f : MixedGauss A → G) (D : MixedGauss A) : G :=
  MixedGauss.resolutionValue f D.chords.toList D

/-- This signed difference is derived by resolving every chord. No skein
relation is required of the input evaluation f, including on nonreal diagrams. -/
theorem resolveAll_arrow [Fintype A] [DecidableEq A] (f : MixedGauss A → G)
    (D : MixedGauss A) (a : A) {b s : Bool} (hm : D.mark a = some (.arrow b s)) :
    resolveAll f D = resolveAll f (D.flip a) + (if s then (1 : ℤ) else -1) •
      resolveAll f (D.singularize a) := by
  have hn : a ∉ D.chords := by simp [MixedGauss.mem_chords,hm]
  have hp := Finset.toList_insert hn
  unfold resolveAll
  rw [D.chords_flip,D.chords_singularize a hm,
    MixedGauss.resolutionValue_perm f hp (D.singularize a)]
  exact MixedGauss.resolutionValue_arrow f D.chords.toList D a hm

theorem mixed_chord_count (W : GPVPositionedWord) (ho : W.Ordered) (sg : ℕ → Bool) :
    (W.mixed sg).chords.card = W.chordLabels.card := by
  have hs : (W.mixed sg).chords.image Subtype.val = W.chordLabels := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (W.mixed_mem_chords ho sg j).mp hj
    · intro hi
      let j : W.ActiveLabel := ⟨i,Finset.mem_union_right _ hi⟩
      exact Finset.mem_image.mpr ⟨j,(W.mixed_mem_chords ho sg j).mpr hi,rfl⟩
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Finset.card hs)

def wordValue (W : GPVPositionedWord) (f : MixedGauss W.ActiveLabel → G)
    (V : GPVPositionedWord) (sg : ℕ → Bool) : G := resolveAll f (readOn W V sg)

/-- Matching the corners of one closed resolution cube is sufficient for a
cutoff at capacity. Its alternating sum is taken in the source convention. -/
def FitsOrderCube [Fintype A] [DecidableEq A] {d : ℕ} (R : ResolutionSystem K S d)
    (close : MixedGauss A → K) (rel : K → K → Prop) (D : MixedGauss A)
    (hlen : D.chords.toList.length = d+1) : Prop :=
  ∃ cube : S, ∀ b : Cube (d+1),
    rel (close (MixedGauss.resolveCube D.chords.toList D (fun i => b (Fin.cast hlen i))))
      (R.resolve cube b)

theorem resolveAll_zero_of_fits [Fintype A] [DecidableEq A] {d : ℕ} (R : ResolutionSystem K S d)
    (close : MixedGauss A → K) (rel : K → K → Prop) (v : K → G)
    (inv : ∀ x y, rel x y → v x = v y) (order : HasOrder R v)
    (D : MixedGauss A) (hlen : D.chords.toList.length = d+1)
    (geo : FitsOrderCube R close rel D hlen) : resolveAll (v ∘ close) D = 0 := by
  obtain ⟨cube,hc⟩ := geo
  unfold resolveAll
  rw [MixedGauss.resolutionValue_eq_altSum,altSum_cast_dimension hlen]
  exact (congrArg (altSum (d+1)) (funext (fun b => inv _ _ (hc b)))).trans (order cube)

/-- Value preservation for the actual integer-weighted release branch.
Below capacity it follows from the cube recursion alone. At capacity the
only geometric input is matching the corners of the new (d+1)-cube;
its alternating sum is then zero by the original finite-type test. -/
theorem actual_backward_from_closed_faces {d : ℕ} (R : ResolutionSystem K S d)
    (W : GPVPositionedWord) (ho : W.Ordered) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (hb : W.forward a = false) (hf : ∀ n, W.BadPosition n → W.pos (a,false) ≤ n)
    (budget : W.chordLabels.card ≤ d) (all : Bool)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (close : MixedGauss W.ActiveLabel → K) (rel : K → K → Prop) (v : K → G)
    (inv : ∀ x y, rel x y → v x = v y) (order : HasOrder R v)
    (face : W.chordLabels.card = d →
      ∀ len, FitsOrderCube R close rel ((W.mixed sg).singularize (pivotLabel W ha)) len) :
    readArrowStep (wordValue W (v ∘ close)) d all pairing W ho sg a =
      wordValue W (v ∘ close) W sg := by
  let D := W.mixed sg
  let i := pivotLabel W ha
  have mark : D.mark i = some (.arrow false (sg a)) := by simp [D,i,pivotLabel,mixed,ha,hb]
  have identity := resolveAll_arrow (v ∘ close) D i mark
  rw [readArrowStep_eq _ _ _ _ ho sg ha hb hf]
  simp only [wordValue,readOn_reverse W sg ha hb,readOn_singularize W sg ha hb,readOn_self]
  by_cases cap : W.chordLabels.card < d
  · simpa only [retainedCoeff,ite_eq_left cap,crossingCoeff] using identity.symm
  · have atCap : W.chordLabels.card = d := le_antisymm budget (Nat.le_of_not_gt cap)
    have len : (D.singularize i).chords.toList.length = d+1 := by
      rw [Finset.length_toList,D.chords_singularize i mark,Finset.card_insert_of_notMem]
      · exact congrArg (·+1) ((mixed_chord_count W ho sg).trans atCap)
      · simp [MixedGauss.mem_chords,mark]
    have zeroVal := resolveAll_zero_of_fits R close rel v inv order (D.singularize i) len (face atCap len)
    rw [zeroVal,smul_zero,add_zero] at identity
    simpa only [retainedCoeff,ite_eq_right cap,zero_zsmul,add_zero] using identity.symm

end
end KnotRemanence.GPVPositionedWord.BackwardSplit
