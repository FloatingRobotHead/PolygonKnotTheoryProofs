module
public import KnotRemanence.GPVActivePackets

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section
variable {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]

theorem MixedGauss.mapMark_mask (D : MixedGauss A) (a : A) (f : GaussMark → GaussMark) :
    (D.mask.setMark a ((D.mark a).map f)).mask =
      (D.setMark a ((D.mark a).map f)).mask := by
  apply MixedGauss.mask_eq_of_agrees
  · rfl
  · intro i j hi hj
    have old (k : A) (hk : (D.mask.setMark a ((D.mark a).map f)).mark k ≠ none) :
        D.mark k ≠ none := by
      by_cases h : k = a
      · subst k
        simpa [MixedGauss.setMark] using hk
      · simpa [MixedGauss.setMark,Function.update_of_ne h,MixedGauss.mask] using hk
    have hi' := old i.1 hi
    have hj' := old j.1 hj
    cases hmi : D.mark i.1 <;> cases hmj : D.mark j.1 <;>
      simp_all [MixedGauss.setMark,MixedGauss.mask]

def ActiveGauss.flip (D : ActiveGauss A) (a : A) : ActiveGauss A :=
  (D.val.flip a).active

def ActiveGauss.singularize (D : ActiveGauss A) (a : A) : ActiveGauss A :=
  (D.val.singularize a).active

def ActiveGauss.resolve (D : ActiveGauss A) (a : A) (positive : Bool) : ActiveGauss A :=
  (D.val.resolve a positive).active

theorem ActiveGauss.flip_restrict (D : ActiveGauss A) (a : A) (s : Finset A)
    (h : a ∈ s) : (D.flip a).restrict s = (D.restrict s).flip a := by
  apply Subtype.ext
  change ((D.val.flip a).mask.restrict s).mask =
    ((D.val.restrict s).mask.flip a).mask
  rw [MixedGauss.restrict_mask,MixedGauss.restrict_flip_active _ _ _ h]
  exact (MixedGauss.mapMark_mask _ a GaussMark.flip).symm

theorem ActiveGauss.flip_passive (D : ActiveGauss A) (a : A) (s : Finset A)
    (h : a ∉ s) : (D.flip a).restrict s = D.restrict s := by
  apply Subtype.ext
  change ((D.val.flip a).mask.restrict s).mask = (D.val.restrict s).mask
  rw [MixedGauss.restrict_mask,MixedGauss.restrict_flip_inactive _ _ _ h]

theorem ActiveGauss.singularize_restrict (D : ActiveGauss A) (a : A) (s : Finset A)
    (h : a ∈ s) : (D.singularize a).restrict (s.erase a) =
      (D.restrict s).singularize a := by
  apply Subtype.ext
  change ((D.val.singularize a).mask.restrict (s.erase a)).mask =
    ((D.val.restrict s).mask.singularize a).mask
  rw [MixedGauss.restrict_mask,MixedGauss.restrict_singularize_active _ _ _ h]
  exact (MixedGauss.mapMark_mask _ a GaussMark.singularize).symm

def ActiveGauss.arrowStep (a : A) (ε : ℤ) (D : ActiveGauss A) :
    FreeAbelianGroup (ActiveGauss A) :=
  FreeAbelianGroup.of (D.flip a) + ε • FreeAbelianGroup.of (D.singularize a)

/-- The normalized signed arrow operator satisfies the GPV local split,
including every passive deletion, for any singular coefficient. -/
theorem ActiveGauss.arrow_localSplit (D : ActiveGauss A) (a : A)
    (ha : a ∈ D.val.arrows) (ε : ℤ) :
    ActiveGauss.subdiagrams.LocalSplit (ActiveGauss.arrowStep a ε)
      (ActiveGauss.arrowStep a ε) D := by
  apply SubdiagramSystem.localSplit_arrow_move ActiveGauss.subdiagrams _ _
    D (D.flip a) (D.singularize a) a ha ε rfl
  · exact D.val.arrows_flip a
  · exact D.val.arrows_singularize a
  · intro t ht
    exact D.flip_passive a t (fun h => Finset.notMem_erase a _ (ht h))
  · intro t ht
    have h : a ∉ t := fun h => Finset.notMem_erase a _ (ht h)
    have hs := D.singularize_restrict a (insert a t) (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert h] at hs
    change FreeAbelianGroup.of ((D.restrict (insert a t)).flip a) +
      ε • FreeAbelianGroup.of ((D.restrict (insert a t)).singularize a) = _
    rw [← D.flip_restrict a (insert a t) (Finset.mem_insert_self _ _),← hs]
    rfl

theorem ActiveGauss.resolve_singularize_same (D : ActiveGauss A) (a : A) {b e : Bool}
    (h : D.val.mark a = some (.arrow b e)) : (D.singularize a).resolve a e = D := by
  apply Subtype.ext
  change ((D.val.singularize a).mask.resolve a e).mask = D.val
  rw [show ((D.val.singularize a).mask.resolve a e).mask =
      ((D.val.singularize a).resolve a e).mask from
        MixedGauss.mapMark_mask _ a (GaussMark.resolve e)]
  rw [MixedGauss.resolve_singularize_same _ _ h,D.property]

theorem ActiveGauss.resolve_singularize_opposite (D : ActiveGauss A) (a : A) {b e : Bool}
    (h : D.val.mark a = some (.arrow b e)) :
    (D.singularize a).resolve a (!e) = D.flip a := by
  apply Subtype.ext
  change ((D.val.singularize a).mask.resolve a (!e)).mask = (D.val.flip a).mask
  rw [show ((D.val.singularize a).mask.resolve a (!e)).mask =
      ((D.val.singularize a).resolve a (!e)).mask from
        MixedGauss.mapMark_mask _ a (GaussMark.resolve (!e))]
  rw [MixedGauss.resolve_singularize_opposite _ _ h]

/-- A singular value defined as positive minus negative determines both
signs of the ordinary crossing-change relation. -/
theorem ActiveGauss.arrow_value (D : ActiveGauss A) (a : A) {b e : Bool}
    (h : D.val.mark a = some (.arrow b e)) (v : ActiveGauss A → G)
    (hv : v (D.singularize a) =
      v ((D.singularize a).resolve a true) - v ((D.singularize a).resolve a false)) :
    v D = v (D.flip a) + (if e then (1 : ℤ) else -1) • v (D.singularize a) := by
  have hs := D.resolve_singularize_same a h
  have ho := D.resolve_singularize_opposite a h
  cases e <;> simp_all

end
end KnotRemanence
