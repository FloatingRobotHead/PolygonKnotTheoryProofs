import ChosenPull
import SingularPullChart
namespace KnotRemanence.Oriented.PullValue
open Set Topology
open GPVPositionedWord GPVPositionedWord.BackwardSplit BackwardValue
noncomputable section

def detBit {n : ℕ} (S : OneHole.PeriodicShadow n) (j : Fin n) :=
  decide (0 < pullPlaneDet (deriv S.curve (S.visit (j,false))) (deriv S.curve (S.visit (j,true))))

def correctMark (δ : Bool) : Option GaussMark → Prop
  | none => False
  | some (.arrow dir s) => s = (dir == δ)
  | some (.chord s) => s = δ

/-- All based endpoint comparisons are checked against geometric visit
times. The same planar determinant controls arrow writhe and the sign of
the positive resolution of a singular chord. Raw false is the earlier visit. -/
structure Display {n : ℕ} (W : GPVPositionedWord) (sg : ℕ → Bool) (S : OneHole.PeriodicShadow n)
    (L : W.ActiveLabel ≃ Fin n) : Prop where
  order : ∀ i j : W.ActiveLabel, ∀ e f : Bool,
    W.pos (i.val,e) < W.pos (j.val,f) ↔ S.visit (L i,e) < S.visit (L j,f)
  sign : ∀ i, correctMark (detBit S (L i)) ((W.mixed sg).mark i)

def Realizable (W : GPVPositionedWord) (sg : ℕ → Bool) : Prop :=
  ∃ (n : ℕ) (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n), Display W sg S L

private theorem mark_flip (δ : Bool) (m : Option GaussMark) (h : correctMark δ m) :
    correctMark δ (m.map GaussMark.flip) := by
  rcases m with _ | (⟨b,s⟩|s)
  · exact h.elim
  · cases δ <;> cases b <;> cases s <;> trivial
  · exact h

private theorem mark_sing (δ : Bool) (m : Option GaussMark) (h : correctMark δ m) :
    correctMark δ (m.map GaussMark.singularize) := by
  rcases m with _ | (⟨b,s⟩|s)
  · exact h.elim
  · cases δ <;> cases b <;> cases s <;> trivial
  · exact h

theorem Display.reverse {n : ℕ} {W : GPVPositionedWord} {sg : ℕ → Bool}
    {S : OneHole.PeriodicShadow n} {L : W.ActiveLabel ≃ Fin n} (D : Display W sg S L)
    {a : ℕ} (ha : a ∈ W.arrows) (hb : W.forward a = false) :
    Display (W.reverse a) (changedSigns sg a) S L := by
  refine ⟨D.order,?_⟩
  change ∀ i : W.ActiveLabel, correctMark (detBit S (L i)) (((W.reverse a).mixed (changedSigns sg a)).mark i)
  intro i
  rw [reverse_mark W sg ha hb i]
  let k := pivotLabel W ha
  by_cases eq : i = k
  · subst i
    change correctMark _ (Function.update (W.mixed sg).mark k _ k)
    rw [Function.update_self]
    exact mark_flip _ _ (D.sign k)
  · change correctMark _ (Function.update (W.mixed sg).mark k _ i)
    rw [Function.update_of_ne eq]
    exact D.sign i

theorem Display.singularize {n : ℕ} {W : GPVPositionedWord} {sg : ℕ → Bool}
    {S : OneHole.PeriodicShadow n} {L : W.ActiveLabel ≃ Fin n} (D : Display W sg S L)
    {a : ℕ} (ha : a ∈ W.arrows) (hb : W.forward a = false) :
    Display (W.singularize a) (changedSigns sg a) S ((singularLabels W ha).symm.trans L) := by
  let J := singularLabels W ha
  constructor
  · intro i j e f
    exact D.order (J.symm i) (J.symm j) e f
  · intro j
    obtain ⟨i,rfl⟩ := J.surjective j
    change correctMark (detBit S (L (J.symm (J i)))) _
    rw [J.symm_apply_apply,singular_mark W sg ha hb i]
    let k := pivotLabel W ha
    by_cases eq : i = k
    · subst i
      simpa [MixedGauss.singularize,MixedGauss.setMark,k,pivotLabel] using mark_sing _ _ (D.sign k)
    · simpa [MixedGauss.singularize,MixedGauss.setMark,Function.update_of_ne eq,k,pivotLabel] using D.sign i

theorem canonical_embedding {n : ℕ} (S : OneHole.PeriodicShadow n) (b : Fin n → Bool) :
    IsEmbedding (closedSource 1 0 (S.lift b)) := by
  have ch : Continuous (S.lift b) := by
    apply continuous_pi; intro i; fin_cases i
    · exact S.smooth.continuous.fst
    · exact S.smooth.continuous.snd
    · exact (OneHole.periodicVisitHeight_smooth _ _).continuous
  have hp : Function.Periodic (S.lift b) 1 := fun t => by
    simp only [OneHole.PeriodicShadow.lift,S.periodic t,OneHole.periodicVisitHeight_periodic _ _ t]
  exact (closedSource_isClosedEmbedding 1 0 _ ch.continuousOn
    (by simpa using (hp 0).symm) (by simpa using S.lift_injOn b)).isEmbedding

/-- The bits used to evaluate the invariant produce the actual direction
and signed writhe of every resolved crossing in the displayed order. -/
theorem Display.readout {n : ℕ} {W : GPVPositionedWord} {sg : ℕ → Bool}
    {S : OneHole.PeriodicShadow n} {L : W.ActiveLabel ≃ Fin n} (D : Display W sg S L)
    (ho : W.Ordered) (p : ℕ → Bool) (i : W.ActiveLabel) :
    let b := bits W sg S L p
    let g := fun t => S.lift b t 2
    let j := L i
    let gap := g (S.visit (j,false))-g (S.visit (j,true))
    let det := pullPlaneDet (deriv S.curve (S.visit (j,false))) (deriv S.curve (S.visit (j,true)))
    (resolvedBy (W.mixed sg) Subtype.val p).mark i =
      some (.arrow (decide (0 < gap)) (decide (0 < gap*det))) := by
  dsimp only
  have early := (D.order i i false true).mp (ho.2.2 _ (Finset.mem_union.mp i.property))
  let δ := pullPlaneDet (deriv S.curve (S.visit (L i,false))) (deriv S.curve (S.visit (L i,true)))
  have nz : δ ≠ 0 := S.transverse _
  have h := D.sign i
  have corner (b : Fin n → Bool) (e : Bool) :
      S.lift b (S.visit (L i,e)) 2 = (if e = b (L i) then -1 else 1) :=
    OneHole.periodicVisitHeight_at _ _ S.inPeriod S.distinct _
  let R := resolvedBy (W.mixed sg) Subtype.val p
  have rb (b s : Bool) (eq : R.mark i = some (.arrow b s)) : bits W sg S L p (L i) = b := by
    change rawBit S (L i) _ = _
    simp only [L.symm_apply_apply]
    change rawBit S (L i) (match R.mark i with | some (.arrow f _) => f | _ => false) = b
    rw [eq]
    simp only [rawBit,early,ite_true]
  have hr : ∃ b s, R.mark i = some (.arrow b s) ∧ s = (b == decide (0<δ)) := by
    change correctMark (decide (0<δ)) ((W.mixed sg).mark i) at h
    rcases hm : (W.mixed sg).mark i with _ | (⟨b,s⟩|s)
    · rw [hm] at h; exact h.elim
    · exact ⟨b,s,by simp [R,resolvedBy,hm,GaussMark.resolve],by simpa only [hm,correctMark] using h⟩
    · simp only [hm,correctMark] at h
      cases he : p i.val <;> cases hb : decide (0<δ) <;>
        simp [R,resolvedBy,hm,GaussMark.resolve,he,h,hb]
  obtain ⟨b,s,eq,sgn⟩ := hr
  have pbit := rb b s eq
  change R.mark i = some (.arrow _ (decide (0 < _ * δ)))
  simp only [eq,corner,pbit]
  subst s
  have neg (hn : δ < 0) : ¬ 0 < δ := not_lt_of_gt hn
  cases b <;> rcases lt_or_gt_of_ne nz with hn|hp
  · norm_num [neg hn]
    linarith
  · norm_num [hp]
    linarith
  · norm_num [neg hn]
  · norm_num [hp]

end
end KnotRemanence.Oriented.PullValue
