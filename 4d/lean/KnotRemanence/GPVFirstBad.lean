module

public import KnotRemanence.DescendingGauss

@[expose] public section
namespace KnotRemanence

variable {A : Type*} [DecidableEq A] [Fintype A]

def MixedGauss.BackwardArrow (D : MixedGauss A) (a : A) : Prop :=
  ∃ s, D.mark a = some (.arrow false s)

/-- Both kinds of obstruction are indexed by the first end of their marked
crossing. For a chord the arrow endpoint immediately before it is the pivot. -/
def MixedGauss.BadAt (D : MixedGauss A) (a : A) : Prop :=
  D.BackwardArrow a ∨ ∃ b e, D.BadChordWitness b e a

def MixedGauss.FirstBad (D : MixedGauss A) (pos : A × Bool → ℕ) (a : A) : Prop :=
  D.BadAt a ∧ ∀ b, D.BadAt b → pos (a,false) ≤ pos (b,false)

theorem MixedGauss.descending_iff_no_bad (D : MixedGauss A) :
    D.Descending ↔ ∀ a, ¬ D.BadAt a := by
  classical
  constructor
  · rintro ⟨ha,hc⟩ a (⟨s,hs⟩ | ⟨b,e,hb,had,hord,hn⟩)
    · exact ha a s hs
    · exact hn (hc b hb e a had hord)
  · intro h
    refine ⟨fun a s hs => h a (Or.inl ⟨s,hs⟩),fun b hb e a ha hord => ?_⟩
    by_contra hn
    exact h a (Or.inr ⟨b,e,hb,ha,hord,hn⟩)

theorem MixedGauss.exists_firstBad (D : MixedGauss A) (pos : A × Bool → ℕ)
    (hd : ¬ D.Descending) : ∃ a, D.FirstBad pos a := by
  classical
  have he : ∃ a, D.BadAt a := by
    by_contra! h
    exact hd ((D.descending_iff_no_bad).mpr h)
  let f := fun a : A => pos (a,false)
  let S := Finset.univ.filter D.BadAt
  have hs (a : A) : a ∈ S ↔ D.BadAt a := by simp [S]
  obtain ⟨a,ha⟩ := he
  have hn : (S.image f).Nonempty := ⟨f a,Finset.mem_image_of_mem _ ((hs a).mpr ha)⟩
  obtain ⟨b,hb,hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ hn)
  refine ⟨b,(hs b).mp hb,fun c hc => ?_⟩
  change f b ≤ f c
  rw [hmin]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((hs c).mpr hc))

theorem MixedGauss.firstBad_unique (D : MixedGauss A) (pos : A × Bool → ℕ)
    (hinj : Function.Injective pos) {a b : A}
    (ha : D.FirstBad pos a) (hb : D.FirstBad pos b) : a = b :=
  congrArg Prod.fst (hinj (le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)))

theorem MixedGauss.backwardArrow_restrict (D : MixedGauss A) (s : Finset A) (a : A) :
    (D.restrict s).BackwardArrow a ↔ a ∈ s ∧ D.BackwardArrow a := by
  unfold MixedGauss.BackwardArrow
  by_cases ha : a ∈ s <;> cases hm : D.mark a with
  | none => simp [MixedGauss.restrict,hm,ha]
  | some m => cases m <;> simp [MixedGauss.restrict,hm,ha]

/-- A restriction can remove obstructions but cannot create one earlier.
This is the order property needed in the affected half of the GPV split. -/
theorem MixedGauss.badAt_of_restrict (D : MixedGauss A) (s : Finset A) (a : A)
    (ha : (D.restrict s).BadAt a) : D.BadAt a := by
  rcases ha with h | ⟨b,e,h⟩
  · exact Or.inl ((D.backwardArrow_restrict s a).mp h).2
  · exact Or.inr ⟨b,e,((D.badChordWitness_restrict s b e a).mp h).2⟩

theorem MixedGauss.firstBad_restrict_arrow (D : MixedGauss A) (pos : A × Bool → ℕ)
    (s : Finset A) {a : A} (ha : D.FirstBad pos a) (hb : D.BackwardArrow a) (hs : a ∈ s) :
    (D.restrict s).FirstBad pos a := by
  refine ⟨Or.inl ((D.backwardArrow_restrict s a).mpr ⟨hs,hb⟩),fun c hc => ?_⟩
  exact ha.2 c (D.badAt_of_restrict s c hc)

theorem MixedGauss.firstBad_restrict_chord (D : MixedGauss A) (pos : A × Bool → ℕ)
    (s : Finset A) {a b : A} {e : Bool} (ha : D.FirstBad pos a)
    (hb : D.BadChordWitness b e a) (hs : b ∈ s) : (D.restrict s).FirstBad pos a := by
  refine ⟨Or.inr ⟨b,e,(D.badChordWitness_restrict s b e a).mpr ⟨hs,hb⟩⟩,fun c hc => ?_⟩
  exact ha.2 c (D.badAt_of_restrict s c hc)

/-- A chord pull at the first bad fragment always acts on a forward arrow.
A backward arrow used as its pivot would have been encountered earlier. -/
theorem MixedGauss.firstBad_chord_pivot_forward (D : MixedGauss A)
    (pos : A × Bool → ℕ) (hends : ∀ b, pos (b,false) ≤ pos (b,true))
    (horder : ∀ i j, D.before i j = decide (pos i < pos j))
    {a b : A} {e : Bool} (ha : D.FirstBad pos a) (hb : D.BadChordWitness b e a) :
    ∃ σ, D.mark b = some (.arrow true σ) := by
  obtain ⟨dir,σ,hbmark⟩ := MixedGauss.mem_arrows.mp hb.1
  cases dir
  · have hleft : pos (b,false) ≤ pos (b,e) := by cases e <;> simp [hends]
    have hbefore : pos (b,e) < pos (a,false) := by simpa [horder] using hb.2.2.1
    exact (not_le_of_gt (hleft.trans_lt hbefore) (ha.2 b (Or.inl ⟨σ,hbmark⟩))).elim
  · exact ⟨σ,hbmark⟩

end KnotRemanence
