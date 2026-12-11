module

public import KnotRemanence.GPVLocalMoves
public import Mathlib.Logic.Function.Basic

@[expose] public section
namespace KnotRemanence

noncomputable section
open Finset

/-- For an arrow, the first bit records whether the earlier strand goes
over. For a chord the sign uses the order of the two strands on the line. -/
inductive GaussMark
  | arrow (overFirst positive : Bool)
  | chord (planePositive : Bool)
  deriving DecidableEq

/-- A finite labelled mixed diagram. Endpoint order is supplied separately
from crossing status, so removing a label preserves the order of others. -/
@[ext] structure MixedGauss (A : Type*) where
  mark : A → Option GaussMark
  before : (A × Bool) → (A × Bool) → Bool

variable {A : Type*} [DecidableEq A] [Fintype A]

def MixedGauss.arrows (D : MixedGauss A) : Finset A :=
  Finset.univ.filter (fun a => (match D.mark a with | some (.arrow _ _) => true | _ => false) = true)

def MixedGauss.chords (D : MixedGauss A) : Finset A :=
  Finset.univ.filter (fun a => (match D.mark a with | some (.chord _) => true | _ => false) = true)

theorem MixedGauss.mem_arrows {D : MixedGauss A} {a : A} :
    a ∈ D.arrows ↔ ∃ b s, D.mark a = some (.arrow b s) := by
  unfold MixedGauss.arrows
  cases h : D.mark a with
  | none => simp [h]
  | some m => cases m <;> simp [h]

theorem MixedGauss.mem_chords {D : MixedGauss A} {a : A} :
    a ∈ D.chords ↔ ∃ s, D.mark a = some (.chord s) := by
  unfold MixedGauss.chords
  cases h : D.mark a with
  | none => simp [h]
  | some m => cases m <;> simp [h]

def MixedGauss.restrict (D : MixedGauss A) (s : Finset A) : MixedGauss A where
  mark a := match D.mark a with
    | some (.arrow b e) => if a ∈ s then some (.arrow b e) else none
    | other => other
  before := D.before

theorem MixedGauss.restrict_all (D : MixedGauss A) : D.restrict D.arrows = D := by
  ext a : 1
  · funext i
    change (D.restrict D.arrows).mark i = D.mark i
    cases h : D.mark i with
    | none => simp [MixedGauss.restrict,h]
    | some m =>
      cases m with
      | arrow b e =>
        have hi : i ∈ D.arrows := MixedGauss.mem_arrows.mpr ⟨b,e,h⟩
        simp [MixedGauss.restrict,h,hi]
      | chord e => simp [MixedGauss.restrict,h]
  · rfl

theorem MixedGauss.arrows_restrict (D : MixedGauss A) (s : Finset A) :
    (D.restrict s).arrows = s ∩ D.arrows := by
  ext a
  simp only [MixedGauss.mem_arrows,Finset.mem_inter,MixedGauss.restrict]
  cases h : D.mark a with
  | none => simp
  | some m => cases m <;> by_cases hs : a ∈ s <;> simp [hs]

theorem MixedGauss.chords_restrict (D : MixedGauss A) (s : Finset A) :
    (D.restrict s).chords = D.chords := by
  ext a
  simp only [MixedGauss.mem_chords,MixedGauss.restrict]
  cases h : D.mark a with
  | none => simp
  | some m => cases m <;> by_cases hs : a ∈ s <;> simp [hs]

theorem MixedGauss.restrict_restrict (D : MixedGauss A) (s t : Finset A) (h : t ⊆ s) :
    (D.restrict s).restrict t = D.restrict t := by
  ext a : 1
  · funext i
    change ((D.restrict s).restrict t).mark i = (D.restrict t).mark i
    cases hm : D.mark i with
    | none => simp [MixedGauss.restrict,hm]
    | some m =>
      cases m with
      | arrow b e =>
        by_cases ht : i ∈ t
        · simp [MixedGauss.restrict,hm,ht,h ht]
        · by_cases hs : i ∈ s <;> simp [MixedGauss.restrict,hm,ht,hs]
      | chord e => simp [MixedGauss.restrict,hm]
  · rfl

def MixedGauss.subdiagrams : SubdiagramSystem A (MixedGauss A) where
  arrows := MixedGauss.arrows
  chords := fun D => D.chords.card
  restrict := MixedGauss.restrict
  restrict_all := MixedGauss.restrict_all
  arrows_restrict D s hs := (D.arrows_restrict s).trans (Finset.inter_eq_left.mpr hs)
  chords_restrict D s _ := congrArg Finset.card (D.chords_restrict s)
  restrict_restrict D s t ht _ := D.restrict_restrict s t ht

def MixedGauss.setMark (D : MixedGauss A) (a : A) (m : Option GaussMark) : MixedGauss A :=
  { D with mark := Function.update D.mark a m }

def GaussMark.flip : GaussMark → GaussMark
  | .arrow b e => .arrow (!b) (!e)
  | .chord e => .chord e

def GaussMark.singularize : GaussMark → GaussMark
  | .arrow b e => .chord (if b then e else !e)
  | .chord e => .chord e

def GaussMark.resolve (positive : Bool) : GaussMark → GaussMark
  | .arrow b e => .arrow b e
  | .chord e => .arrow (positive == e) positive

theorem GaussMark.flip_singularize (m : GaussMark) :
    m.flip.singularize = m.singularize := by
  cases m with
  | arrow b e => cases b <;> cases e <;> decide
  | chord _ => rfl

theorem GaussMark.singularize_resolve_same (b e : Bool) :
    (GaussMark.arrow b e).singularize.resolve e = GaussMark.arrow b e := by
  cases b <;> cases e <;> decide

theorem GaussMark.singularize_resolve_opposite (b e : Bool) :
    (GaussMark.arrow b e).singularize.resolve (!e) = (GaussMark.arrow b e).flip := by
  cases b <;> cases e <;> decide

def MixedGauss.flip (D : MixedGauss A) (a : A) : MixedGauss A :=
  D.setMark a ((D.mark a).map GaussMark.flip)

def MixedGauss.singularize (D : MixedGauss A) (a : A) : MixedGauss A :=
  D.setMark a ((D.mark a).map GaussMark.singularize)

def MixedGauss.resolve (D : MixedGauss A) (a : A) (positive : Bool) : MixedGauss A :=
  D.setMark a ((D.mark a).map (GaussMark.resolve positive))

theorem MixedGauss.arrows_flip (D : MixedGauss A) (a : A) : (D.flip a).arrows = D.arrows := by
  ext i
  by_cases hi : i = a
  · subst i
    simp only [MixedGauss.mem_arrows,MixedGauss.flip,MixedGauss.setMark,Function.update_self]
    cases h : D.mark a with
    | none => simp
    | some m => cases m <;> simp [GaussMark.flip]
  · simp [MixedGauss.mem_arrows,MixedGauss.flip,MixedGauss.setMark,Function.update_of_ne hi]

theorem MixedGauss.arrows_singularize (D : MixedGauss A) (a : A) :
    (D.singularize a).arrows = D.arrows.erase a := by
  ext i
  by_cases hi : i = a
  · subst i
    simp only [MixedGauss.mem_arrows,MixedGauss.singularize,MixedGauss.setMark,
      Function.update_self,Finset.notMem_erase]
    cases h : D.mark a with
    | none => simp
    | some m => cases m <;> simp [GaussMark.singularize]
  · simp [MixedGauss.mem_arrows,MixedGauss.singularize,MixedGauss.setMark,Function.update_of_ne hi,hi]

theorem MixedGauss.restrict_flip_inactive (D : MixedGauss A) (a : A) (s : Finset A)
    (h : a ∉ s) : (D.flip a).restrict s = D.restrict s := by
  ext i : 1
  · funext j
    by_cases hj : j = a
    · subst j
      simp only [MixedGauss.restrict,MixedGauss.flip,MixedGauss.setMark,Function.update_self]
      cases hm : D.mark a with
      | none => rfl
      | some m => cases m <;> simp [GaussMark.flip,h]
    · simp [MixedGauss.restrict,MixedGauss.flip,MixedGauss.setMark,Function.update_of_ne hj]
  · rfl

theorem MixedGauss.resolve_singularize_same (D : MixedGauss A) (a : A) {b e : Bool}
    (h : D.mark a = some (.arrow b e)) : (D.singularize a).resolve a e = D := by
  ext i : 1
  · funext j
    by_cases hj : j = a
    · subst j
      simp [MixedGauss.resolve,MixedGauss.singularize,MixedGauss.setMark,h,
        GaussMark.singularize_resolve_same]
    · simp [MixedGauss.resolve,MixedGauss.singularize,MixedGauss.setMark,Function.update_of_ne hj]
  · rfl

theorem MixedGauss.resolve_singularize_opposite (D : MixedGauss A) (a : A) {b e : Bool}
    (h : D.mark a = some (.arrow b e)) : (D.singularize a).resolve a (!e) = D.flip a := by
  ext i : 1
  · funext j
    by_cases hj : j = a
    · subst j
      simp [MixedGauss.resolve,MixedGauss.singularize,MixedGauss.flip,MixedGauss.setMark,h,
        GaussMark.singularize_resolve_opposite]
    · simp [MixedGauss.resolve,MixedGauss.singularize,MixedGauss.flip,MixedGauss.setMark,
        Function.update_of_ne hj]
  · rfl

theorem MixedGauss.restrict_flip_active (D : MixedGauss A) (a : A) (s : Finset A)
    (h : a ∈ s) : (D.flip a).restrict s = (D.restrict s).flip a := by
  ext : 1
  · funext j
    by_cases hj : j = a
    · subst j
      simp only [MixedGauss.restrict,MixedGauss.flip,MixedGauss.setMark,Function.update_self]
      cases hm : D.mark a with
      | none => rfl
      | some m => cases m <;> simp [GaussMark.flip,h]
    · simp [MixedGauss.restrict,MixedGauss.flip,MixedGauss.setMark,Function.update_of_ne hj]
  · rfl

theorem MixedGauss.restrict_singularize_active (D : MixedGauss A) (a : A) (s : Finset A)
    (h : a ∈ s) : (D.singularize a).restrict (s.erase a) = (D.restrict s).singularize a := by
  ext : 1
  · funext j
    by_cases hj : j = a
    · subst j
      simp only [MixedGauss.restrict,MixedGauss.singularize,MixedGauss.setMark,Function.update_self]
      cases hm : D.mark a with
      | none => rfl
      | some m => cases m <;> simp [GaussMark.singularize,h]
    · simp [MixedGauss.restrict,MixedGauss.singularize,MixedGauss.setMark,Function.update_of_ne hj,hj]
  · rfl

theorem MixedGauss.chords_flip (D : MixedGauss A) (a : A) :
    (D.flip a).chords = D.chords := by
  ext j
  by_cases hj : j = a
  · subst j
    simp only [MixedGauss.mem_chords,MixedGauss.flip,MixedGauss.setMark,Function.update_self]
    cases h : D.mark a with
    | none => simp
    | some m => cases m <;> simp [GaussMark.flip]
  · simp [MixedGauss.mem_chords,MixedGauss.flip,MixedGauss.setMark,Function.update_of_ne hj]

theorem MixedGauss.chords_singularize (D : MixedGauss A) (a : A) {b e : Bool}
    (h : D.mark a = some (.arrow b e)) : (D.singularize a).chords = insert a D.chords := by
  ext i
  by_cases hi : i = a
  · subst i
    simp [MixedGauss.mem_chords,MixedGauss.singularize,MixedGauss.setMark,h,GaussMark.singularize]
  · simp [MixedGauss.mem_chords,MixedGauss.singularize,MixedGauss.setMark,Function.update_of_ne hi,hi]

theorem MixedGauss.degree_flip (D : MixedGauss A) (a : A) :
    (MixedGauss.subdiagrams (A := A)).degree (D.flip a) = MixedGauss.subdiagrams.degree D := by
  change (D.flip a).arrows.card+(D.flip a).chords.card = D.arrows.card+D.chords.card
  rw [D.arrows_flip,D.chords_flip]

theorem MixedGauss.degree_singularize (D : MixedGauss A) (a : A) {b e : Bool}
    (h : D.mark a = some (.arrow b e)) :
    (MixedGauss.subdiagrams (A := A)).degree (D.singularize a) = MixedGauss.subdiagrams.degree D := by
  change (D.singularize a).arrows.card+(D.singularize a).chords.card = D.arrows.card+D.chords.card
  have ha : a ∈ D.arrows := MixedGauss.mem_arrows.mpr ⟨b,e,h⟩
  have hc : a ∉ D.chords := by simp [MixedGauss.mem_chords,h]
  rw [D.arrows_singularize,D.chords_singularize a h,Finset.card_erase_of_mem ha,
    Finset.card_insert_of_notMem hc]
  have hpos := Finset.card_pos.mpr ⟨a,ha⟩
  omega

/-- The explicit signed arrow move on mixed diagrams. -/
def MixedGauss.arrowMove (D : MixedGauss A) (a : A) (ε : ℤ) : FreeAbelianGroup (MixedGauss A) :=
  FreeAbelianGroup.of (D.flip a) + ε • FreeAbelianGroup.of (D.singularize a)

/-- The concrete arrow move satisfies the local split whenever the pivot is
retained. The mixed diagram operations prove the needed restriction laws. -/
theorem MixedGauss.arrowMove_localSplit (D : MixedGauss A) (a : A)
    (ha : a ∈ D.arrows) (ε : ℤ) :
    (MixedGauss.subdiagrams (A := A)).LocalSplit (fun x => x.arrowMove a ε)
      (fun x => x.arrowMove a ε) D := by
  apply SubdiagramSystem.localSplit_arrow_move MixedGauss.subdiagrams _ _ D (D.flip a)
    (D.singularize a) a ha ε rfl (D.arrows_flip a) (D.arrows_singularize a)
  · intro t ht
    exact D.restrict_flip_inactive a t (fun h => Finset.notMem_erase _ _ (ht h))
  · intro t ht
    have hna : a ∉ t := fun h => Finset.notMem_erase _ _ (ht h)
    change (D.restrict (insert a t)).arrowMove a ε = _
    unfold MixedGauss.arrowMove
    have h1 := D.restrict_flip_active a (insert a t) (Finset.mem_insert_self _ _)
    have h2 := D.restrict_singularize_active a (insert a t) (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hna] at h2
    change _ = FreeAbelianGroup.of ((D.flip a).restrict (insert a t)) +
      ε • FreeAbelianGroup.of ((D.singularize a).restrict t)
    rw [← h1,← h2]

/-- Evaluation of the signed arrow move is exactly the skein relation. -/
theorem MixedGauss.evaluate_arrowMove {G : Type*} [AddCommGroup G]
    (f : MixedGauss A → G) (D : MixedGauss A) (a : A) {b e : Bool}
    (h : D.mark a = some (.arrow b e))
    (hs : f (D.singularize a) =
      f ((D.singularize a).resolve a true) - f ((D.singularize a).resolve a false)) :
    FreeAbelianGroup.lift f (D.arrowMove a (if e then 1 else -1)) = f D := by
  have hs₀ := D.resolve_singularize_same a h
  have hs₁ := D.resolve_singularize_opposite a h
  simp only [MixedGauss.arrowMove,map_add,map_zsmul,FreeAbelianGroup.lift_apply_of]
  cases e
  · change (D.singularize a).resolve a true = _ at hs₁
    rw [hs,hs₀,hs₁]
    simp only [Bool.false_eq_true,ite_false,neg_smul,one_zsmul]
    abel
  · change (D.singularize a).resolve a false = _ at hs₁
    rw [hs,hs₀,hs₁]
    simp only [ite_true,one_zsmul]
    abel

end
end KnotRemanence
