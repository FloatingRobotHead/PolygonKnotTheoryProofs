import RealizedSignedShadow
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.BackwardSplit GPVPositionedWord.ChordSplit BackwardValue
noncomputable section

structure Drawing (W : GPVPositionedWord) (sg : ℕ → Bool) where
  count : ℕ
  shadow : OneHole.PeriodicShadow count
  labels : W.ActiveLabel ≃ Fin count
  shows : Display W sg shadow labels

theorem Drawing.real {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg) : Realizable W sg :=
  ⟨D.count,D.shadow,D.labels,D.shows⟩

/-- Chunk 6 supplies the actual new shadow, its geometric visits and
determinants, and one supported singular pull. A backward crossing needs
no geometric input beyond the parent's displayed smooth projection. -/
def MoveGeometry {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg) :
    W.FirstMove → Type
  | .arrow .. => PUnit
  | .chord a c e .. =>
    Σ B : Drawing (child W sg a c e) (childSigns W sg c e),
      SingularChart W (child W sg a c e) sg (childSigns W sg c e) D.shadow B.shadow D.labels B.labels

def signedAfter {W : GPVPositionedWord} (m : W.FirstMove) (sg : ℕ → Bool) :=
  outputSigns m W sg (PullRule.newSigns m sg).1 (PullRule.newSigns m sg).2

/-- Evaluate a child on the displayed shadow for that move. A crossing
change keeps the original label carrier; a pull uses the new carrier. -/
def childValue {G : Type*} [AddCommGroup G] (v : Curve → G)
    {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg) :
    (m : W.FirstMove) → MoveGeometry D m → GPVPositionedWord → G
  | .arrow a .., _, U =>
    wordValue W (extended (fun J => v J-v unknot) ∘ closeOnShadow D.shadow D.labels) U (changedSigns sg a)
  | .chord a c e .., B, U =>
    wordValue (child W sg a c e)
      (extended (fun J => v J-v unknot) ∘ closeOnShadow B.1.shadow B.1.labels) U (childSigns W sg c e)

/-- Both cases of the actually selected reduction, including the cutoff.
The geometry supplied at a pull has no hypotheses about invariant values,
resolution cubes, or isotopy of resolved knots. -/
theorem realized_step {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G) (inv : Invariant v)
    (ord : HasOrder (system d) v) {W : GPVPositionedWord} (ho : W.Ordered) {sg : ℕ → Bool}
    (D : Drawing W sg) (budget : W.chordLabels.card ≤ d) (m : W.FirstMove) (C : MoveGeometry D m) :
    let coeff := fun (_ : GPVPositionedWord) => crossingCoeff sg
    let how := fun (_ : GPVPositionedWord) => PullRule.pairing sg
    (∀ b ∈ (reduction d false coeff how).step ⟨W,ho⟩, Realizable b.2.val (signedAfter m sg)) ∧
    stepValue d false coeff how ⟨W,ho⟩ (childValue v D m C) = value v W sg D.shadow D.labels := by
  cases m with
  | arrow a ha hb hf =>
    dsimp only
    constructor
    · intro b mem
      rw [reduction_step_of_firstMove (.arrow a ha hb hf)] at mem
      change _ ∈ _ :: (if W.chordLabels.card < d then _ else []) at mem
      rcases List.mem_cons.mp mem with eq|mem
      · subst b
        exact ⟨_,_,_,D.shows.reverse ha hb⟩
      · split at mem
        next => obtain rfl := List.mem_singleton.mp mem; exact ⟨_,_,_,D.shows.singularize ha hb⟩
        next => simp at mem
    · exact fixedShadow_backward_value v inv ord W ho sg ha hb hf budget false
        (fun _ => PullRule.pairing sg) D.shadow D.labels
  | chord a c e ha hc hb hi hf =>
    obtain ⟨B,box⟩ := C
    dsimp only
    have h := chosen_pull_value v inv ho ha hc hb hi hf d sg D.shadow B.shadow D.labels B.labels box.resolutions
    constructor
    · intro b mem
      change Realizable b.2.val (childSigns W sg c e)
      rw [(h.1 b mem).2]
      exact B.real
    · rw [chord_stepValue ho ha hc hb hi hf]
      simp only [packetChoices,Bool.false_eq_true,ite_false,Finset.sum_singleton]
      change value v (child W sg a c e) (childSigns W sg c e) B.shadow B.labels = _
      have ho' : (child W sg a c e).Ordered := W.pull_ordered ho ha hc
        (W.fresh_not_mem 0) (W.fresh_not_mem 1) (by omega) (Finset.Subset.refl _) hb
        (fun h => by subst e; exact ho.tail_remote_after ha hc hb hi)
      exact (chart_value v inv ho ho' rfl box.resolutions).symm

/-- One endpoint records realizability and singular-value preservation of P
together with the signed subdiagram split into affected and passive terms for Q. -/
theorem chunk_seven_of_move_geometry {G : Type*} [AddCommGroup G] {d : ℕ}
    (v : Curve → G) (inv : Invariant v) (ord : HasOrder (system d) v)
    {W : GPVPositionedWord} (ho : W.Ordered) {sg : ℕ → Bool} (D : Drawing W sg)
    (budget : W.chordLabels.card ≤ d) (m : W.FirstMove) (C : MoveGeometry D m) :
    let coeff := fun (_ : GPVPositionedWord) => crossingCoeff sg
    let how := fun (_ : GPVPositionedWord) => PullRule.pairing sg
    let after := fun V => outputSigns m V sg (PullRule.newSigns m sg).1 (PullRule.newSigns m sg).2
    (∀ b ∈ (reduction d false coeff how).step ⟨W,ho⟩, Realizable b.2.val (after W)) ∧
    stepValue d false coeff how ⟨W,ho⟩ (childValue v D m C) = value v W sg D.shadow D.labels ∧
    stepValue d false coeff how ⟨W,ho⟩ (fun V => ChordSplit.expansion V (after W)) =
      ∑ t ∈ (W.arrows.erase m.pivot).powerset,
        ((let V := W.keepArrows (insert m.pivot t)
          stepValue d true coeff how ⟨V,keepArrows_ordered ho _⟩ (fun U => term U (after V))) +
          term (W.keepArrows t) sg) := by
  have step := realized_step v inv ord ho D budget m C
  exact ⟨step.1,step.2,PullRule.determined_split ho m d sg⟩

end
end KnotRemanence.Oriented.PullValue
