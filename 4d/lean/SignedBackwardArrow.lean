module

public import FreshPullPackets
public import PositionedMoveSelection
@[expose] public section
namespace KnotRemanence.GPVPositionedWord.BackwardSplit

open Finset FreshPackets
noncomputable section

/-- At a backward crossing the earlier visit is under. Both the switched
crossing and the new singular chord therefore have the opposite sign bit. -/
def changedSigns (sg : ℕ → Bool) (a : ℕ) : ℕ → Bool := Function.update sg a (!sg a)

def crossingCoeff (sg : ℕ → Bool) (a : ℕ) : ℤ := if sg a then 1 else -1

def retainedCoeff (W : GPVPositionedWord) (d : ℕ) (sg : ℕ → Bool) (a : ℕ) : ℤ :=
  if W.chordLabels.card < d then crossingCoeff sg a else 0

variable {G : Type*} [AddCommGroup G]

/-- Read the released reducer's actual list, with the signed decoration for
a backward-arrow move. The theorem below supplies the first-move hypothesis. -/
def readArrowStep (F : GPVPositionedWord → (ℕ → Bool) → G) (d : ℕ) (all : Bool)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (W : GPVPositionedWord) (ho : W.Ordered) (sg : ℕ → Bool) (a : ℕ) : G :=
  (((reduction d all (fun _ => crossingCoeff sg) pairing).step ⟨W,ho⟩).map
    (fun b => b.1 • F b.2.1 (changedSigns sg a))).sum

def expansion (F : GPVPositionedWord → (ℕ → Bool) → G) (W : GPVPositionedWord)
    (sg : ℕ → Bool) : G :=
  ∑ t ∈ W.arrows.powerset, F (W.keepArrows t) sg

variable {W : GPVPositionedWord}

/-- This formula inspects the actual list on both sides of the cutoff.
At capacity its only entry is the switched diagram. -/
theorem readArrowStep_eq (F : GPVPositionedWord → (ℕ → Bool) → G) (d : ℕ) (all : Bool)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (ho : W.Ordered) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows) (hb : W.forward a = false)
    (hf : ∀ n, W.BadPosition n → W.pos (a,false) ≤ n) :
    readArrowStep F d all pairing W ho sg a =
      F (W.reverse a) (changedSigns sg a) +
        retainedCoeff W d sg a • F (W.singularize a) (changedSigns sg a) := by
  unfold readArrowStep
  rw [reduction_step_of_firstMove (.arrow a ha hb hf) ho]
  by_cases cap : W.chordLabels.card < d <;> simp [FirstMove.branches,cap,retainedCoeff]

private theorem passive_match (ho : W.Ordered) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    {t : Finset ℕ} (ht : t ⊆ W.arrows.erase a) :
    Match ((W.reverse a).keepArrows t) (W.keepArrows t) (changedSigns sg a) sg (Equiv.refl ℕ) := by
  have not_a (i : ℕ) (hi : i ∈ ((W.reverse a).keepArrows t).arrows ∪
      ((W.reverse a).keepArrows t).chordLabels) : i ≠ a := by
    rcases Finset.mem_union.mp hi with har | hch
    · exact (Finset.mem_erase.mp (ht (Finset.mem_inter.mp har).2)).1
    · exact fun eq => ho.separate ha (eq ▸ hch)
  refine ⟨by simp [keepArrows,reverse],by simp [keepArrows,reverse],fun _ _ _ => rfl,?_,?_⟩
  · intro i hi
    exact Function.update_of_ne (not_a i (Finset.mem_union_left _ hi)) _ _
  · intro i hi
    exact Function.update_of_ne (not_a i hi) _ _

private theorem singular_keep (W : GPVPositionedWord) (a : ℕ) (t : Finset ℕ) :
    (W.singularize a).keepArrows t = (W.keepArrows (insert a t)).singularize a := by
  have he : W.arrows.erase a ∩ t = (W.arrows ∩ insert a t).erase a := by
    ext i
    by_cases hi : i = a <;> simp [hi,and_comm]
  simp only [keepArrows,singularize,he]

/-- The complete signed split for the chosen backward-arrow branch. On the
right the reducer is rerun on each restriction retaining the pivot. The
complementary restriction contributes unchanged. The two terms have the
same sign convention for every choice of the cutoff, including d = 0. -/
theorem chosen_backward_split (F : GPVPositionedWord → (ℕ → Bool) → G)
    (hF : ∀ {X Y s t r}, Match X Y s t r → F X s = F Y t)
    (d : ℕ) (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (ho : W.Ordered) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows) (hb : W.forward a = false)
    (hf : ∀ n, W.BadPosition n → W.pos (a,false) ≤ n) :
    readArrowStep (expansion F) d false pairing W ho sg a =
      ∑ t ∈ (W.arrows.erase a).powerset,
        (readArrowStep F d true pairing (W.keepArrows (insert a t))
          (keepArrows_ordered ho _) sg a + F (W.keepArrows t) sg) := by
  rw [readArrowStep_eq _ _ _ _ ho sg ha hb hf]
  let newSign := changedSigns sg a
  let coeff := retainedCoeff W d sg a
  let old := W.arrows.erase a
  have hex : insert a old = W.arrows := Finset.insert_erase ha
  have hflip := Finset.sum_powerset_insert (Finset.notMem_erase a W.arrows)
    (fun t => F ((W.reverse a).keepArrows t) newSign)
  rw [hex] at hflip
  change (∑ t ∈ W.arrows.powerset, F ((W.reverse a).keepArrows t) newSign) +
      coeff • (∑ t ∈ old.powerset, F ((W.singularize a).keepArrows t) newSign) = _
  rw [hflip,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t h
  have ht : t ⊆ W.arrows.erase a := Finset.mem_powerset.mp h
  have has : a ∈ (W.keepArrows (insert a t)).arrows :=
    Finset.mem_inter.mpr ⟨ha,Finset.mem_insert_self _ _⟩
  have first : ∀ n, (W.keepArrows (insert a t)).BadPosition n →
      (W.keepArrows (insert a t)).pos (a,false) ≤ n :=
    fun n hn => hf n (badPosition_of_keepArrows _ hn)
  rw [readArrowStep_eq _ _ _ _ (keepArrows_ordered ho _) sg has hb first]
  have passive : F ((W.reverse a).keepArrows t) newSign = F (W.keepArrows t) sg :=
    hF (passive_match ho sg ha ht)
  rw [passive,singular_keep]
  change _ + F ((W.keepArrows (insert a t)).reverse a) newSign + coeff • _ =
    (F ((W.keepArrows (insert a t)).reverse a) newSign + coeff • _) + _
  abel

/-- The sign decoration of the two children is exactly the released
mixed-diagram sign convention. The equality is on the whole old carrier,
which retains the same labels when the chosen arrow becomes singular. -/
def singularLabels (W : GPVPositionedWord) {a : ℕ} (ha : a ∈ W.arrows) :
    W.ActiveLabel ≃ (W.singularize a).ActiveLabel :=
  Equiv.subtypeEquivRight (fun i => by
    change i ∈ W.arrows ∪ W.chordLabels ↔ i ∈ W.arrows.erase a ∪ insert a W.chordLabels
    by_cases h : i = a <;> simp [h,ha])

theorem reverse_mark (W : GPVPositionedWord) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (hb : W.forward a = false) (i : W.ActiveLabel) :
    ((W.reverse a).mixed (changedSigns sg a)).mark i =
      ((W.mixed sg).flip ⟨a,Finset.mem_union_left _ ha⟩).mark i := by
  let pivot : W.ActiveLabel := ⟨a,Finset.mem_union_left _ ha⟩
  by_cases eq : i.val = a
  · have ip : i = pivot := Subtype.ext eq
    subst i
    simp [pivot,MixedGauss.flip,MixedGauss.setMark,reverse,mixed,changedSigns,ha,hb,GaussMark.flip]
  · have hn : i ≠ pivot := fun h => eq (congrArg Subtype.val h)
    change _ = ((W.mixed sg).flip pivot).mark i
    simp only [MixedGauss.flip,MixedGauss.setMark,Function.update_of_ne hn]
    simp [reverse,mixed,changedSigns,Function.update_of_ne eq]

theorem singular_mark (W : GPVPositionedWord) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (hb : W.forward a = false) (i : W.ActiveLabel) :
    ((W.singularize a).mixed (changedSigns sg a)).mark (singularLabels W ha i) =
      ((W.mixed sg).singularize ⟨a,Finset.mem_union_left _ ha⟩).mark i := by
  let pivot : W.ActiveLabel := ⟨a,Finset.mem_union_left _ ha⟩
  change (if i.val ∈ W.arrows.erase a then some (GaussMark.arrow (W.forward i.val) (changedSigns sg a i.val))
    else some (GaussMark.chord (changedSigns sg a i.val))) = _
  by_cases eq : i.val = a
  · have ip : i = pivot := Subtype.ext eq
    subst i
    simp [pivot,MixedGauss.singularize,MixedGauss.setMark,mixed,changedSigns,ha,hb,
      GaussMark.singularize]
  · have hn : i ≠ pivot := fun h => eq (congrArg Subtype.val h)
    change _ = ((W.mixed sg).singularize pivot).mark i
    simp only [MixedGauss.singularize,MixedGauss.setMark,Function.update_of_ne hn]
    simp [mixed,changedSigns,eq]

theorem branch_endpoint_orders (W : GPVPositionedWord) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows)
    (i j : W.ActiveLabel) (e f : Bool) :
    (((W.reverse a).mixed (changedSigns sg a)).before (i,e) (j,f) =
      (W.mixed sg).before (i,e) (j,f)) ∧
    (((W.singularize a).mixed (changedSigns sg a)).before
        (singularLabels W ha i,e) (singularLabels W ha j,f) =
      (W.mixed sg).before (i,e) (j,f)) := ⟨rfl,rfl⟩

/-- Invariant values need only the signed crossing difference and vanishing
of the singular value if the cutoff is reached. This is the arrow part of
value preservation, separated from producing geometric resolutions. -/
theorem actual_backward_value (F : GPVPositionedWord → (ℕ → Bool) → G) (d : ℕ) (all : Bool)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (ho : W.Ordered) (sg : ℕ → Bool) {a : ℕ} (ha : a ∈ W.arrows) (hb : W.forward a = false)
    (hf : ∀ n, W.BadPosition n → W.pos (a,false) ≤ n)
    (skein : F (W.singularize a) (changedSigns sg a) =
      if sg a then F W sg - F (W.reverse a) (changedSigns sg a)
      else F (W.reverse a) (changedSigns sg a) - F W sg)
    (cutoff : d ≤ W.chordLabels.card → F (W.singularize a) (changedSigns sg a) = 0) :
    readArrowStep F d all pairing W ho sg a = F W sg := by
  rw [readArrowStep_eq _ _ _ _ ho sg ha hb hf]
  by_cases cap : W.chordLabels.card < d
  · cases hs : sg a <;> simp [retainedCoeff,cap,crossingCoeff,hs,skein]
  · have hz := cutoff (Nat.le_of_not_gt cap)
    rw [hz] at skein
    simp only [retainedCoeff,ite_eq_right cap,zero_zsmul,add_zero]
    cases hs : sg a
    · exact sub_eq_zero.mp (by simpa only [hs,Bool.false_eq_true,ite_false] using skein.symm)
    · exact (sub_eq_zero.mp (by simpa only [hs,ite_true] using skein.symm)).symm


end
end KnotRemanence.GPVPositionedWord.BackwardSplit
