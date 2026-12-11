module

public import KnotRemanence.GPVFirstBad

@[expose] public section
namespace KnotRemanence

open Finset
noncomputable section

variable {A : Type*} [DecidableEq A] [Fintype A]

/-- The order table of a Gauss diagram is meaningful only on endpoints
whose labels are present. Normalize all its other entries to false. -/
def MixedGauss.mask (D : MixedGauss A) : MixedGauss A where
  mark := D.mark
  before i j := (D.mark i.1).isSome && (D.mark j.1).isSome && D.before i j

theorem MixedGauss.mask_idempotent (D : MixedGauss A) : D.mask.mask = D.mask := by
  ext : 1
  · rfl
  · funext i j
    cases hi : D.mark i.1 <;> cases hj : D.mark j.1 <;> simp [MixedGauss.mask,hi,hj]

theorem MixedGauss.mask_eq_of_agrees {D E : MixedGauss A}
    (hm : D.mark = E.mark)
    (ho : ∀ i j, D.mark i.1 ≠ none → D.mark j.1 ≠ none → D.before i j = E.before i j) :
    D.mask = E.mask := by
  ext : 1
  · exact hm
  · funext i j
    have hi := congrFun hm i.1
    have hj := congrFun hm j.1
    change ((D.mark i.1).isSome && (D.mark j.1).isSome && D.before i j) =
      ((E.mark i.1).isSome && (E.mark j.1).isSome && E.before i j)
    rw [← hi,← hj]
    cases h₁ : D.mark i.1 <;> cases h₂ : D.mark j.1 <;> simp [h₁,h₂]
    exact ho i j (by simp [h₁]) (by simp [h₂])

theorem MixedGauss.restrict_mark_none_of_none (D : MixedGauss A) (s : Finset A)
    {a : A} (ha : D.mark a = none) : (D.restrict s).mark a = none := by
  simp [MixedGauss.restrict,ha]

theorem MixedGauss.restrict_mask (D : MixedGauss A) (s : Finset A) :
    (D.mask.restrict s).mask = (D.restrict s).mask := by
  apply MixedGauss.mask_eq_of_agrees
  · rfl
  · intro i j hi hj
    change (D.restrict s).mark i.1 ≠ none at hi
    change (D.restrict s).mark j.1 ≠ none at hj
    have h₁ : D.mark i.1 ≠ none := fun h => hi (D.restrict_mark_none_of_none s h)
    have h₂ : D.mark j.1 ≠ none := fun h => hj (D.restrict_mark_none_of_none s h)
    cases hmi : D.mark i.1 with
    | none => exact (h₁ hmi).elim
    | some _ =>
      cases hmj : D.mark j.1 with
      | none => exact (h₂ hmj).elim
      | some _ => simp [MixedGauss.restrict,MixedGauss.mask,hmi,hmj]

abbrev ActiveGauss (A : Type*) := { D : MixedGauss A // D.mask = D }

def MixedGauss.active (D : MixedGauss A) : ActiveGauss A :=
  ⟨D.mask,D.mask_idempotent⟩

def ActiveGauss.restrict (D : ActiveGauss A) (s : Finset A) : ActiveGauss A :=
  (D.val.restrict s).active

theorem ActiveGauss.restrict_all (D : ActiveGauss A) :
    D.restrict D.val.arrows = D := by
  apply Subtype.ext
  change (D.val.restrict D.val.arrows).mask = D.val
  rw [D.val.restrict_all,D.property]

theorem MixedGauss.arrows_mask (D : MixedGauss A) : D.mask.arrows = D.arrows := rfl

theorem MixedGauss.chords_mask (D : MixedGauss A) : D.mask.chords = D.chords := rfl

theorem ActiveGauss.arrows_restrict (D : ActiveGauss A) (s : Finset A) :
    (D.restrict s).val.arrows = s ∩ D.val.arrows :=
  (MixedGauss.arrows_mask _).trans (D.val.arrows_restrict s)

theorem ActiveGauss.chords_restrict (D : ActiveGauss A) (s : Finset A) :
    (D.restrict s).val.chords = D.val.chords :=
  (MixedGauss.chords_mask _).trans (D.val.chords_restrict s)

theorem ActiveGauss.restrict_restrict (D : ActiveGauss A) {s t : Finset A} (h : t ⊆ s) :
    (D.restrict s).restrict t = D.restrict t := by
  apply Subtype.ext
  change (((D.val.restrict s).mask).restrict t).mask = (D.val.restrict t).mask
  rw [MixedGauss.restrict_mask,D.val.restrict_restrict s t h]

def ActiveGauss.subdiagrams : SubdiagramSystem A (ActiveGauss A) where
  arrows := fun D => D.val.arrows
  chords := fun D => D.val.chords.card
  restrict := ActiveGauss.restrict
  restrict_all := ActiveGauss.restrict_all
  arrows_restrict D s hs := (D.arrows_restrict s).trans (Finset.inter_eq_left.mpr hs)
  chords_restrict D s _ := congrArg Finset.card (D.chords_restrict s)
  restrict_restrict D _ _ ht _ := D.restrict_restrict ht

/-- Pull the chosen endpoint past its chord and add two fresh crossing
labels. The new order and the two signed directions are the chart data.
The pivot's original crossing mark is retained. -/
def MixedGauss.insertPullPair (D : MixedGauss A) (u v : A) (du su dv sv : Bool)
    (order : (A × Bool) → (A × Bool) → Bool) : MixedGauss A where
  mark := Function.update (Function.update D.mark u (some (.arrow du su))) v (some (.arrow dv sv))
  before := order

theorem MixedGauss.insertPullPair_arrows (D : MixedGauss A) (u v : A)
    (du su dv sv : Bool) (order : (A × Bool) → (A × Bool) → Bool) :
    (D.insertPullPair u v du su dv sv order).arrows = insert u (insert v D.arrows) := by
  ext a
  by_cases hv : a = v
  · subst a
    simp [MixedGauss.insertPullPair,MixedGauss.mem_arrows]
  by_cases hu : a = u
  · subst a
    simp [MixedGauss.insertPullPair,MixedGauss.mem_arrows,hv,Function.update_of_ne]
  · simp [MixedGauss.insertPullPair,MixedGauss.mem_arrows,hu,hv,Function.update_of_ne]

theorem MixedGauss.insertPullPair_chords (D : MixedGauss A) (u v : A)
    (hu : D.mark u = none) (hv : D.mark v = none)
    (du su dv sv : Bool) (order : (A × Bool) → (A × Bool) → Bool) :
    (D.insertPullPair u v du su dv sv order).chords = D.chords := by
  ext a
  by_cases h₁ : a = v
  · subst a
    simp [MixedGauss.insertPullPair,MixedGauss.mem_chords,hv]
  by_cases h₂ : a = u
  · subst a
    simp [MixedGauss.insertPullPair,MixedGauss.mem_chords,hu,h₁,Function.update_of_ne]
  · simp [MixedGauss.insertPullPair,MixedGauss.mem_chords,h₁,h₂,Function.update_of_ne]

/-- The move is invisible in the passive half of the subdiagram split.
Only the order on retained endpoints needs to agree. -/
theorem MixedGauss.insertPullPair_passive (D : MixedGauss A) (u v : A) (t : Finset A)
    (hu : D.mark u = none) (hv : D.mark v = none) (htu : u ∉ t) (htv : v ∉ t)
    (du su dv sv : Bool) (order : (A × Bool) → (A × Bool) → Bool)
    (ho : ∀ i j, (D.restrict t).mark i.1 ≠ none → (D.restrict t).mark j.1 ≠ none →
      order i j = D.before i j) :
    ((D.insertPullPair u v du su dv sv order).restrict t).active = (D.restrict t).active := by
  have hm : ((D.insertPullPair u v du su dv sv order).restrict t).mark = (D.restrict t).mark := by
    funext a
    by_cases h₁ : a = v
    · subst a
      simp [MixedGauss.insertPullPair,MixedGauss.restrict,hv,htv]
    by_cases h₂ : a = u
    · subst a
      simp [MixedGauss.insertPullPair,MixedGauss.restrict,hu,htu,h₁,Function.update_of_ne]
    · simp [MixedGauss.insertPullPair,MixedGauss.restrict,h₁,h₂,Function.update_of_ne]
  apply Subtype.ext
  apply MixedGauss.mask_eq_of_agrees hm
  intro i j hi hj
  rw [hm] at hi hj
  exact ho i j hi hj

end
end KnotRemanence
