module

public import KnotRemanence.MixedGaussDiagrams
public import KnotRemanence.GPVExtension
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace KnotRemanence

variable {A G : Type*} [DecidableEq A] [Fintype A] [AddCommGroup G]

/-- The descending condition for a signed mixed Gauss word. All arrows
point forward. Between any arrow endpoint and the later head of a chord
there is already a chord endpoint, so the immediate predecessor of a
chord's first endpoint can never be an arrow endpoint. -/
def MixedGauss.Descending (D : MixedGauss A) : Prop :=
  (∀ a s, D.mark a ≠ some (.arrow false s)) ∧
  ∀ a ∈ D.arrows, ∀ e : Bool, ∀ c ∈ D.chords, D.before (a,e) (c,false) = true →
    ∃ k ∈ D.chords, ∃ f : Bool, D.before (a,e) (k,f) = true ∧
      D.before (k,f) (c,false) = true

/-- Restriction never removes a chord that separates an arrow from a chord.
Thus descending diagrams stay descending under every arrow restriction. -/
theorem MixedGauss.descending_restrict {D : MixedGauss A} (h : D.Descending) (s : Finset A) :
    (D.restrict s).Descending := by
  constructor
  · intro a e he
    apply h.1 a e
    change (match D.mark a with
       | some (.arrow b p) => if a ∈ s then some (.arrow b p) else none
       | other => other) = some (.arrow false e) at he
    cases hm : D.mark a with
    | none => simp [hm] at he
    | some m =>
      cases m <;> by_cases ha : a ∈ s <;> simp [hm,ha] at he ⊢
      exact he
  · intro a ha e c hc hbefore
    rw [D.arrows_restrict] at ha
    rw [D.chords_restrict] at hc
    obtain ⟨k,hk,f,hl,hr⟩ := h.2 a (Finset.mem_inter.mp ha).2 e c hc hbefore
    exact ⟨k,by rwa [D.chords_restrict],f,hl,hr⟩

def MixedGauss.chordPart (D : MixedGauss A) : MixedGauss A := D.restrict ∅

theorem MixedGauss.chordPart_restrict (D : MixedGauss A) (s : Finset A) :
    (D.restrict s).chordPart = D.chordPart := D.restrict_restrict s ∅ (Finset.empty_subset s)

theorem MixedGauss.chord_table_constant_on_restrictions (g : MixedGauss A → G)
    (D : MixedGauss A) (s : Finset A) :
    g (D.restrict s).chordPart = g D.chordPart :=
  congrArg g (D.chordPart_restrict s)

/-- The actuality table is evaluated on the chord part. This gives the
constant-value property needed for the descending coefficient cancellation. -/
theorem MixedGauss.descending_extension_constant (M : DiagramReduction (MixedGauss A))
    (hM : ∀ D, M.descending D ↔ D.Descending) (table : MixedGauss A → G)
    (D : MixedGauss A) (hd : D.Descending) (s : Finset A) :
    M.extend (fun x => table x.chordPart) (D.restrict s) =
      M.extend (fun x => table x.chordPart) D := by
  rw [M.extend_descending _ ((hM _).mpr (D.descending_restrict hd s)),
    M.extend_descending _ ((hM _).mpr hd)]
  exact D.chord_table_constant_on_restrictions table s

/-- An arrow endpoint witnesses a bad chord if it lies before the chord's
first endpoint with no chord endpoint between them. -/
def MixedGauss.BadChordWitness (D : MixedGauss A) (a : A) (e : Bool) (c : A) : Prop :=
  a ∈ D.arrows ∧ c ∈ D.chords ∧ D.before (a,e) (c,false) = true ∧
    ¬ ∃ k ∈ D.chords, ∃ f : Bool, D.before (a,e) (k,f) = true ∧
      D.before (k,f) (c,false) = true

theorem MixedGauss.badChordWitness_restrict (D : MixedGauss A) (s : Finset A)
    (a : A) (e : Bool) (c : A) :
    (D.restrict s).BadChordWitness a e c ↔ a ∈ s ∧ D.BadChordWitness a e c := by
  unfold MixedGauss.BadChordWitness
  rw [D.arrows_restrict,D.chords_restrict]
  change
    (a ∈ s ∩ D.arrows ∧ c ∈ D.chords ∧ D.before (a,e) (c,false) = true ∧
      ¬ ∃ k ∈ D.chords, ∃ f : Bool, D.before (a,e) (k,f) = true ∧
        D.before (k,f) (c,false) = true) ↔ _
  rw [Finset.mem_inter]
  tauto

/-- In a finite word ordered by endpoint position, a bad chord has an
immediate arrow predecessor. Selecting the last arrow before the chord
makes that predecessor canonical up to identical endpoint positions. -/
theorem MixedGauss.badChord_has_immediate_predecessor (D : MixedGauss A)
    (pos : A × Bool → ℕ) (horder : ∀ i j, D.before i j = decide (pos i < pos j))
    {a c : A} {e : Bool} (h : D.BadChordWitness a e c) :
    ∃ b ∈ D.arrows, ∃ f : Bool, pos (b,f) < pos (c,false) ∧
      ∀ k, k ∈ D.arrows ∨ k ∈ D.chords → ∀ q : Bool,
        ¬ (pos (b,f) < pos (k,q) ∧ pos (k,q) < pos (c,false)) := by
  classical
  obtain ⟨ha,hc,hab,hn⟩ := h
  have ha' : pos (a,e) < pos (c,false) := by simpa [horder] using hab
  let S := (D.arrows ×ˢ (Finset.univ : Finset Bool)).filter (fun x => pos x < pos (c,false))
  have ham : (a,e) ∈ S := by simp [S,ha,ha']
  have hnonempty : (S.image pos).Nonempty := ⟨pos (a,e),Finset.mem_image_of_mem pos ham⟩
  let m := (S.image pos).max' hnonempty
  have hm : m ∈ S.image pos := Finset.max'_mem _ _
  obtain ⟨⟨b,f⟩,hb,hbval⟩ := Finset.mem_image.mp hm
  have hmem (b : A) (f : Bool) :
      (b,f) ∈ S ↔ b ∈ D.arrows ∧ pos (b,f) < pos (c,false) := by simp [S]
  obtain ⟨hba,hbc⟩ := (hmem b f).mp hb
  refine ⟨b,hba,f,hbc,fun k hk q hbetween => ?_⟩
  rcases hk with hk | hk
  · have hkn := Finset.mem_image_of_mem pos ((hmem k q).mpr ⟨hk,hbetween.2⟩)
    exact (not_le_of_gt hbetween.1) ((Finset.le_max' _ _ hkn).trans_eq hbval.symm)
  · apply hn
    have hprev : pos (a,e) ≤ pos (b,f) :=
      (Finset.le_max' _ _ (Finset.mem_image_of_mem pos ham)).trans_eq hbval.symm
    exact ⟨k,hk,q,by simp [horder,hprev.trans_lt hbetween.1],by simp [horder,hbetween.2]⟩

end KnotRemanence
