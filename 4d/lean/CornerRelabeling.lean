import GlobalDrawingValue
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight BackwardValue
noncomputable section
variable {G : Type*} [AddCommGroup G]

private theorem signedSum_perm {xs ys : List ℕ} (perm : xs.Perm ys) (f : (ℕ → Bool) → G) :
    signedSum xs f = signedSum ys f := by
  induction perm generalizing f with
  | nil => rfl
  | cons x h ih => simp only [signedSum,ih]
  | swap x y l =>
    by_cases h : x = y
    · subst y; rfl
    · simp only [signedSum,Function.update_comm h]; abel
  | trans h k ih ik => exact (ih f).trans (ik f)

private theorem signedSum_reindex {ι : Type*} (l : List ι) (s t : ι → ℕ)
    (hs : Function.Injective s) (ht : Function.Injective t) (f g : (ℕ → Bool) → G)
    (c : ∀ p q, (∀ i, p (s i) = q (t i)) → f p = g q) :
    signedSum (l.map s) f = signedSum (l.map t) g := by
  induction l generalizing f g with
  | nil => exact c _ _ (fun _ => rfl)
  | cons x l ih =>
    simp only [List.map_cons,signedSum]
    congr 1 <;> apply ih <;> intro p q pq <;> apply c <;> intro i <;> by_cases e : i=x
    all_goals first | subst i; simp | simp [Function.update_of_ne (hs.ne e),Function.update_of_ne (ht.ne e),pq]

def Drawing.corner {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg)
    (p : ℕ → Bool) : Curve :=
  closeOnShadow D.shadow D.labels (resolvedBy (W.mixed sg) Subtype.val p)

/-- Equality of the singular evaluations allows different names and enumeration
orders for the chord sites and different choices of base clock on each corner. -/
theorem value_of_corner_relabel (v : Curve → G) (inv : Invariant v)
    {W V : GPVPositionedWord} (ow : W.Ordered) (ov : V.Ordered)
    {s t : ℕ → Bool} (D : Drawing W s) (E : Drawing V t)
    (e : W.chordLabels ≃ V.chordLabels)
    (corners : ∀ p q, (∀ i : W.chordLabels, p i.val = q (e i).val) →
      SameOrientedType (D.corner p) (E.corner q)) :
    value v W s D.shadow D.labels = value v V t E.shadow E.labels := by
  let l := W.chordLabels.attach.toList
  let target : W.chordLabels → ℕ := fun i => (e i).val
  have inj : Function.Injective target := Subtype.val_injective.comp e.injective
  have perm : (l.map target).Perm (namedLabels V.chordLabels) := by
    apply (List.perm_ext_iff_of_nodup (W.chordLabels.attach.nodup_toList.map inj)
      (V.chordLabels.attach.nodup_toList.map Subtype.val_injective)).mpr
    intro a
    simp only [List.mem_map,Finset.mem_toList,Finset.mem_attach,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨e.symm i,congrArg Subtype.val (e.apply_symm_apply i)⟩
  unfold value
  rw [wordValue_named W ow,wordValue_named V ov,←signedSum_perm perm]
  apply signedSum_reindex l Subtype.val target Subtype.val_injective inj
  intro p q pq
  exact extended_same _ (fun K J hK eq => congrArg (fun z => z-v unknot) (inv K J hK eq)) (corners p q pq)

end
end KnotRemanence.Oriented.PullValue
