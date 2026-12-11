import ChunkSeven
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.BackwardSplit GPVPositionedWord.ChordSplit BackwardValue
noncomputable section

private theorem resolution_rename {A B G : Type*} [DecidableEq A] [DecidableEq B] [AddCommGroup G]
    (e : A ≃ B) (f : MixedGauss A → G) (g : MixedGauss B → G)
    (agree : ∀ U V, (∀ j, U.mark j = V.mark (e j)) → f U = g V)
    (l : List A) (U : MixedGauss A) (V : MixedGauss B) (h : ∀ j, U.mark j = V.mark (e j)) :
    MixedGauss.resolutionValue f l U = MixedGauss.resolutionValue g (l.map e) V := by
  induction l generalizing U V with
  | nil => exact agree U V h
  | cons a l ih =>
    have child (b : Bool) (j : A) : (U.resolve a b).mark j = (V.resolve (e a) b).mark (e j) := by
      by_cases eq : j = a
      · subst j; simp [MixedGauss.resolve,MixedGauss.setMark,h]
      · simp [MixedGauss.resolve,MixedGauss.setMark,Function.update_of_ne eq,
          Function.update_of_ne (e.injective.ne eq),h]
    exact congrArg₂ (·-·) (ih _ _ (child true)) (ih _ _ (child false))

theorem resolveAll_rename {A B G : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [AddCommGroup G] (e : A ≃ B) (f : MixedGauss A → G) (g : MixedGauss B → G)
    (agree : ∀ U V, (∀ j, U.mark j = V.mark (e j)) → f U = g V)
    (U : MixedGauss A) (V : MixedGauss B) (h : ∀ j, U.mark j = V.mark (e j)) :
    resolveAll f U = resolveAll g V := by
  have perm : (U.chords.toList.map e).Perm V.chords.toList := by
    apply (List.perm_ext_iff_of_nodup (U.chords.nodup_toList.map e.injective) V.chords.nodup_toList).mpr
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [List.mem_map, MixedGauss.mem_chords,h]
  exact (resolution_rename e f g agree _ _ _ h).trans (MixedGauss.resolutionValue_perm g perm _)

private theorem intrinsic_on {G : Type*} [AddCommGroup G] {n : ℕ} (v : Curve → G)
    (W V : GPVPositionedWord) (sg : ℕ → Bool) (S : OneHole.PeriodicShadow n)
    (L : W.ActiveLabel ≃ Fin n) (e : W.ActiveLabel ≃ V.ActiveLabel) (tag : ∀ i, (e i).val = i.val) :
    wordValue W (extended (fun J => v J-v unknot) ∘ closeOnShadow S L) V sg =
      value v V sg S (e.symm.trans L) := by
  unfold value wordValue
  rw [readOn_self]
  apply resolveAll_rename e
  · intro U T h
    apply congrArg (extended _)
    change closedSource 1 0 (S.lift (heightBits S L U)) = closedSource 1 0 (S.lift (heightBits S _ T))
    suffices he : heightBits S L U = heightBits S (e.symm.trans L) T by rw [he]
    funext j
    change rawBit S j _ = rawBit S j _
    rw [h (L.symm j)]
    rfl
  · intro i
    have hit := Finset.mem_union.mp (e i).property
    rw [tag i] at hit
    by_cases ha : i.val ∈ V.arrows
    · simp [readOn,mixed,tag,ha]
    · simp [readOn,mixed,tag,ha,hit.resolve_left ha]

def Drawing.switched {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg)
    {a : ℕ} (ha : a ∈ W.arrows) (hb : W.forward a = false) :
    Drawing (W.reverse a) (changedSigns sg a) :=
  ⟨_,D.shadow,D.labels,D.shows.reverse ha hb⟩

def Drawing.marked {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg)
    {a : ℕ} (ha : a ∈ W.arrows) (hb : W.forward a = false) :
    Drawing (W.singularize a) (changedSigns sg a) :=
  ⟨_,D.shadow,(singularLabels W ha).symm.trans D.labels,D.shows.singularize ha hb⟩

structure Physical where
  word : OrderedWord
  signs : ℕ → Bool
  drawing : Drawing word.val signs

def Physical.eval {G : Type*} [AddCommGroup G] (v : Curve → G) (X : Physical) :=
  value v X.word.val X.signs X.drawing.shadow X.drawing.labels

/-- The actual classical children with a geometric representative attached to
each output. Every child can be used as a new input. -/
def physicalStep (d : ℕ) (X : Physical) : (m : X.word.val.FirstMove) →
    MoveGeometry X.drawing m → List (ℤ × Physical)
  | .arrow a ha hb _, _ =>
    (1,⟨⟨_,reverse_ordered X.word.property a⟩,_,X.drawing.switched ha hb⟩) ::
      (if X.word.val.chordLabels.card < d then
        [(crossingCoeff X.signs a,⟨⟨_,singularize_ordered X.word.property ha⟩,_,X.drawing.marked ha hb⟩)]
       else [])
  | .chord a c e ha hc hb hi _, B =>
    [(1,⟨⟨_,X.word.val.pull_ordered X.word.property ha hc
      (X.word.val.fresh_not_mem 0) (X.word.val.fresh_not_mem 1) (by omega) (Finset.Subset.refl _) hb
      (fun h => by subst e; exact X.word.property.tail_remote_after ha hc hb hi)⟩,_,B.1⟩)]

theorem physical_projection (d : ℕ) (X : Physical) (m : X.word.val.FirstMove) (C : MoveGeometry X.drawing m) :
    ((physicalStep d X m C).map (fun x => (x.1,x.2.word.val))) =
    (((reduction d false (fun _ => crossingCoeff X.signs) (fun _ => PullRule.pairing X.signs)).step X.word).map
      (fun x => (x.1,x.2.val))) := by
  cases m with
  | arrow a ha hb hf =>
    rw [reduction_step_of_firstMove (.arrow a ha hb hf)]
    by_cases cap : X.word.val.chordLabels.card < d <;> simp [physicalStep,FirstMove.branches,cap]
  | chord a c e ha hc hb hi hf =>
    exact (chosen_child X.word.property ha hc hb hi hf d X.signs).symm

theorem physical_eval {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G) (inv : Invariant v)
    (ord : HasOrder (system d) v) (X : Physical) (budget : X.word.val.chordLabels.card ≤ d)
    (m : X.word.val.FirstMove) (C : MoveGeometry X.drawing m) :
    ((physicalStep d X m C).map (fun x => x.1 • x.2.eval v)).sum = X.eval v := by
  cases m with
  | arrow a ha hb hf =>
    let W := X.word.val
    let sg := changedSigns X.signs a
    let D := X.drawing
    let F := wordValue W (extended (fun J => v J-v unknot) ∘ closeOnShadow D.shadow D.labels)
    have R := fixedShadow_backward_value v inv ord W X.word.property X.signs ha hb hf budget false
      (fun _ => PullRule.pairing X.signs) D.shadow D.labels
    change readArrowStep F d false (fun _ => PullRule.pairing X.signs) W X.word.property X.signs a = F W X.signs at R
    rw [readArrowStep_eq F d false _ (W := W) X.word.property X.signs ha hb hf] at R
    have flip : F (W.reverse a) sg = value v (W.reverse a) sg D.shadow D.labels :=
      intrinsic_on v W (W.reverse a) sg D.shadow D.labels (Equiv.refl _) (fun _ => rfl)
    have sing : F (W.singularize a) sg = value v (W.singularize a) sg D.shadow ((singularLabels W ha).symm.trans D.labels) :=
      intrinsic_on v W _ sg D.shadow D.labels (singularLabels W ha) (fun _ => rfl)
    change F (W.reverse a) sg + retainedCoeff W d X.signs a • F (W.singularize a) sg = _ at R
    rw [flip,sing] at R
    by_cases cap : W.chordLabels.card < d
    · simpa [physicalStep,Physical.eval,Drawing.switched,Drawing.marked,retainedCoeff,W,sg,D,F,cap,value]
        using R
    · simpa [physicalStep,Physical.eval,Drawing.switched,Drawing.marked,retainedCoeff,W,sg,D,F,cap,value]
        using R
  | chord a c e ha hc hb hi hf =>
    obtain ⟨B,box⟩ := C
    have hp : (child X.word.val X.signs a c e).Ordered := X.word.val.pull_ordered X.word.property ha hc
      (X.word.val.fresh_not_mem 0) (X.word.val.fresh_not_mem 1) (by omega) (Finset.Subset.refl _) hb
      (fun h => by subst e; exact X.word.property.tail_remote_after ha hc hb hi)
    simpa [physicalStep,Physical.eval,child,branch,packet] using (chart_value v inv X.word.property hp rfl box.resolutions).symm

end
end KnotRemanence.Oriented.PullValue
