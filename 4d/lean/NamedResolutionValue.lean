import FixedShadowBackward
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.BackwardSplit
noncomputable section

variable {A G : Type*} [AddCommGroup G]

/-- Resolve by named chord labels. Ordinary arrows stay exactly as drawn. -/
def resolvedBy (D : MixedGauss A) (tag : A → ℕ) (positive : ℕ → Bool) : MixedGauss A where
  mark j := (D.mark j).map (fun m => m.resolve (positive (tag j)))
  before := D.before

def signedSum : List ℕ → ((ℕ → Bool) → G) → G
  | [], f => f (fun _ => true)
  | a::l, f => signedSum l (fun p => f (Function.update p a true)) -
    signedSum l (fun p => f (Function.update p a false))

private theorem resolve_idempotent (m : GaussMark) (b c : Bool) : (m.resolve b).resolve c = m.resolve b := by
  cases m <;> rfl

theorem resolvedBy_one [DecidableEq A] (D : MixedGauss A) (tag : A → ℕ)
    (inj : Function.Injective tag) (p : ℕ → Bool) (i : A) (b : Bool) :
    resolvedBy (D.resolve i b) tag p = resolvedBy D tag (Function.update p (tag i) b) := by
  ext : 1
  · funext j
    by_cases h : j = i
    · subst j
      simp [resolvedBy,MixedGauss.resolve,MixedGauss.setMark,Option.map_map,Function.comp_def,resolve_idempotent]
    · simp [resolvedBy,MixedGauss.resolve,MixedGauss.setMark,Function.update_of_ne h,
        Function.update_of_ne (inj.ne h)]
  · rfl

private theorem resolve_chord_mem [Fintype A] [DecidableEq A] (D : MixedGauss A) {a i : A} {b : Bool}
    (h : i ∈ (D.resolve a b).chords) : i ≠ a ∧ i ∈ D.chords := by
  obtain ⟨s,hs⟩ := MixedGauss.mem_chords.mp h
  by_cases hi : i = a
  · subst i
    simp only [MixedGauss.resolve,MixedGauss.setMark,Function.update_self] at hs
    cases hm : D.mark a with
    | none => simp [hm] at hs
    | some m => cases m <;> simp [hm,GaussMark.resolve] at hs
  · exact ⟨hi,MixedGauss.mem_chords.mpr ⟨s,by
      simpa [MixedGauss.resolve,MixedGauss.setMark,Function.update_of_ne hi] using hs⟩⟩

/-- Recursion on all marked chords is identical to a signed sum over
global names. This comparison works with a different finite carrier on
each side of the pull. -/
theorem resolution_list_eq [Fintype A] [DecidableEq A] (f : MixedGauss A → G)
    (tag : A → ℕ) (inj : Function.Injective tag) (l : List A) (D : MixedGauss A)
    (cover : ∀ j ∈ D.chords, j ∈ l) :
    MixedGauss.resolutionValue f l D = signedSum (l.map tag) (fun p => f (resolvedBy D tag p)) := by
  induction l generalizing D with
  | nil =>
    change f D = f (resolvedBy D tag _)
    apply congrArg f
    ext : 1
    · funext j
      cases hm : D.mark j with
      | none => simp [resolvedBy,hm]
      | some m =>
        cases m with
        | arrow b s => simp [resolvedBy,hm,GaussMark.resolve]
        | chord s => exact (List.not_mem_nil (cover j (MixedGauss.mem_chords.mpr ⟨s,hm⟩))).elim
    · rfl
  | cons a l ih =>
    have child (b : Bool) (j : A) (hj : j ∈ (D.resolve a b).chords) : j ∈ l := by
      obtain ⟨ne,old⟩ := resolve_chord_mem D hj
      exact (List.mem_cons.mp (cover j old)).resolve_left ne
    simp only [MixedGauss.resolutionValue,List.map_cons,signedSum,
      ih _ (child true),ih _ (child false),resolvedBy_one _ _ inj]

def namedLabels (c : Finset ℕ) : List ℕ := c.attach.toList.map Subtype.val

/-- Intrinsic singular value, with all corners indexed solely by the
old natural-number labels. Adding two ordinary crossings changes the
active carrier but does not change this index set. -/
theorem wordValue_named (W : GPVPositionedWord) (ho : W.Ordered) (sg : ℕ → Bool)
    (f : MixedGauss W.ActiveLabel → G) :
    wordValue W f W sg = signedSum (namedLabels W.chordLabels)
      (fun p => f (resolvedBy (W.mixed sg) Subtype.val p)) := by
  let emb (j : W.chordLabels) : W.ActiveLabel := ⟨j.val,Finset.mem_union_right _ j.property⟩
  have hinj : Function.Injective emb := fun i j h => Subtype.ext (congrArg (fun k : W.ActiveLabel => k.val) h)
  let l := W.chordLabels.attach.toList.map emb
  have mem (i : W.ActiveLabel) : i ∈ l ↔ i ∈ (W.mixed sg).chords := by
    rw [W.mixed_mem_chords ho sg i]
    constructor
    · rintro hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact j.property
    · intro hi
      exact List.mem_map.mpr ⟨⟨i.val,hi⟩,Finset.mem_toList.mpr (Finset.mem_attach _ _),Subtype.ext rfl⟩
  have nodup : l.Nodup := W.chordLabels.attach.nodup_toList.map hinj
  have perm : (W.mixed sg).chords.toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nodup).mpr (fun i => by simp [mem])
  unfold wordValue resolveAll
  rw [readOn_self,MixedGauss.resolutionValue_perm f perm,
    resolution_list_eq f Subtype.val Subtype.val_injective l _ (fun i => (mem i).mpr)]
  simp [l,namedLabels,List.map_map,Function.comp_def,emb]

end
end KnotRemanence.Oriented.PullValue
