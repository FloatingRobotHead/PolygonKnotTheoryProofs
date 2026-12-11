module

public import KnotRemanence.GPVPositionedGauss
@[expose] public section
namespace KnotRemanence.GPVPositionedWord.FreshPackets

open Finset
noncomputable section

/-- First send z to u, then send the transported w to v. This also works
when the pairs overlap, for example when w = u. -/
def pairPerm (z w u v : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap z u).trans (Equiv.swap (Equiv.swap z u w) v)

theorem pairPerm_left {z w u v : ℕ} (hzw : z ≠ w) (huv : u ≠ v) :
    pairPerm z w u v z = u := by
  have h : u ≠ Equiv.swap z u w := by
    simpa only [Equiv.swap_apply_left] using (Equiv.swap z u).injective.ne hzw
  simp [pairPerm,Equiv.swap_apply_of_ne_of_ne h huv]

theorem pairPerm_right (z w u v : ℕ) : pairPerm z w u v w = v := by
  simp [pairPerm]

theorem pairPerm_fixed {z w u v i : ℕ} (hz : i ≠ z) (hw : i ≠ w) (hu : i ≠ u) (hv : i ≠ v) :
    pairPerm z w u v i = i := by
  have h₀ : Equiv.swap z u i = i := Equiv.swap_apply_of_ne_of_ne hz hu
  have h₁ : i ≠ Equiv.swap z u w := by
    rw [← h₀]
    exact (Equiv.swap z u).injective.ne hw
  simp [pairPerm,h₀,Equiv.swap_apply_of_ne_of_ne h₁ hv]

/-- All signs in the pre-existing diagram may be arbitrary. The two new
signs are assigned in their respective chart roles. -/
def pullSign (old : ℕ → Bool) (u v : ℕ) (su sv : Bool) (i : ℕ) : Bool :=
  if i = u then su else if i = v then sv else old i

/-- Active positions are matched exactly. This is stronger than equality
of their strict-order comparisons. Auxiliary entries may differ. -/
structure Match (W V : GPVPositionedWord) (sg tg : ℕ → Bool) (r : Equiv.Perm ℕ) : Prop where
  arrows : W.arrows.image r = V.arrows
  chords : W.chordLabels.image r = V.chordLabels
  positions : ∀ i ∈ W.arrows ∪ W.chordLabels, ∀ e, W.pos (i,e) = V.pos (r i,e)
  forward : ∀ i ∈ W.arrows, W.forward i = V.forward (r i)
  signs : ∀ i ∈ W.arrows ∪ W.chordLabels, sg i = tg (r i)

variable {W V : GPVPositionedWord} {sg tg : ℕ → Bool} {r : Equiv.Perm ℕ}

theorem Match.mem_arrows (h : Match W V sg tg r) (i : ℕ) :
    r i ∈ V.arrows ↔ i ∈ W.arrows := by rw [← h.arrows]; simp

theorem Match.mem_active (h : Match W V sg tg r) (i : ℕ) :
    r i ∈ V.arrows ∪ V.chordLabels ↔ i ∈ W.arrows ∪ W.chordLabels := by
  rw [← h.arrows,← h.chords]
  simp

def Match.labels (h : Match W V sg tg r) : W.ActiveLabel ≃ V.ActiveLabel :=
  { toFun := fun i => ⟨r i,(h.mem_active i).mpr i.property⟩
    invFun := fun j => ⟨r.symm j,(h.mem_active _).mp (by rw [r.apply_symm_apply]; exact j.property)⟩
    left_inv := fun i => Subtype.ext (r.symm_apply_apply i)
    right_inv := fun j => Subtype.ext (r.apply_symm_apply j) }

/-- The actual mixed diagram has the same signed mark on each corresponding
label and the same comparisons on all pairs of endpoint visits. -/
theorem Match.mixed (h : Match W V sg tg r) :
    (∀ i, (W.mixed sg).mark i = (V.mixed tg).mark (h.labels i)) ∧
    (∀ i j e f, (W.mixed sg).before (i,e) (j,f) =
      (V.mixed tg).before (h.labels i,e) (h.labels j,f)) := by
  constructor
  · intro i
    change (if i.val ∈ W.arrows then some (GaussMark.arrow (W.forward i) (sg i)) else some (GaussMark.chord (sg i))) = (if r i.val ∈ V.arrows then some (GaussMark.arrow (V.forward (r i)) (tg (r i))) else some (GaussMark.chord (tg (r i))))
    by_cases hi : i.val ∈ W.arrows
    · simp only [hi,ite_true,(h.mem_arrows _).mpr hi,h.forward _ hi,h.signs _ i.property]
    · simp only [hi,ite_false,mt (h.mem_arrows _).mp hi,h.signs _ i.property]
  · intro i j e f
    change decide (W.pos (i.val,e) < W.pos (j.val,f)) =
      decide (V.pos (r i.val,e) < V.pos (r j.val,f))
    rw [h.positions _ i.property,h.positions _ j.property]

/-- Relabel the pivot and its two new crossings as a packet. All options
are preserved in both reductions (full packet only, or seven subpackets). -/
theorem packetChoices_image {a z w u v : ℕ} (r : Equiv.Perm ℕ)
    (ha : r a = a) (hz : r z = u) (hw : r w = v) (all : Bool) :
    (packetChoices all a z w).image (Finset.image r) = packetChoices all a u v := by
  cases all
  · simp [packetChoices,ha,hz,hw]
  · have he : ∀ t : Finset ℕ, t.image r = ∅ ↔ t = ∅ := fun _ => Finset.image_eq_empty
    ext t
    simp only [packetChoices,ite_true,Finset.mem_image,Finset.mem_erase,Finset.mem_powerset]
    constructor
    · rintro ⟨s,⟨hne,hs⟩,rfl⟩
      exact ⟨fun h => hne ((he s).mp h),by simpa [ha,hz,hw] using Finset.image_mono (f := ⇑r) hs⟩
    · rintro ⟨hne,ht⟩
      have ha' : r.symm a = a := (r.symm_apply_eq.mpr ha.symm)
      have hz' : r.symm u = z := (r.symm_apply_eq.mpr hz.symm)
      have hw' : r.symm v = w := (r.symm_apply_eq.mpr hw.symm)
      refine ⟨t.image r.symm,⟨fun h => hne (Finset.image_eq_empty.mp h),?_⟩,?_⟩
      · have hi := Finset.image_mono (f := ⇑r.symm) ht
        simpa only [Finset.image_insert,Finset.image_singleton,ha',hz',hw'] using hi
      · ext i
        simp [Finset.image_image]

private theorem image_fixed (s : Finset ℕ) (r : Equiv.Perm ℕ) (h : ∀ i ∈ s, r i = i) :
    s.image r = s := by
  ext i
  constructor
  · rintro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    simpa only [h j hj] using hj
  · exact fun hi => Finset.mem_image.mpr ⟨i,hi,h i hi⟩

/-- Core comparison for two distinct pairs of fresh names, even if their
numerical ranges overlap. The hypothesis only mentions labels still present
at this reduction step. -/
theorem pull_match {W : GPVPositionedWord} {a z w u v : ℕ}
    (ha : a ∈ W.arrows)
    (hz : z ∉ W.arrows ∪ W.chordLabels) (hw : w ∉ W.arrows ∪ W.chordLabels)
    (hu : u ∉ W.arrows ∪ W.chordLabels) (hv : v ∉ W.arrows ∪ W.chordLabels)
    (hzw : z ≠ w) (huv : u ≠ v) (c : ℕ) (e pairing : Bool)
    (old : ℕ → Bool) (su sv : Bool) (t : Finset ℕ) (ht : t ⊆ {a,z,w}) :
    let r := pairPerm z w u v
    Match (W.pull a c e pairing z w t) (W.pull a c e pairing u v (t.image r))
      (pullSign old z w su sv) (pullSign old u v su sv) r := by
  let r := pairPerm z w u v
  have rz : r z = u := pairPerm_left hzw huv
  have rw' : r w = v := pairPerm_right _ _ _ _
  have fixed (i : ℕ) (hi : i ∈ W.arrows ∪ W.chordLabels) : r i = i :=
    pairPerm_fixed (fun g => hz (g ▸ hi)) (fun g => hw (g ▸ hi))
      (fun g => hu (g ▸ hi)) (fun g => hv (g ▸ hi))
  have hfa := image_fixed (W.arrows.erase a) r (fun i hi => fixed i (Finset.mem_union_left _ (Finset.mem_of_mem_erase hi)))
  have hfc := image_fixed W.chordLabels r (fun i hi => fixed i (Finset.mem_union_right _ hi))
  have classify (i : ℕ) (hi : i ∈ (W.pull a c e pairing z w t).arrows ∪
      (W.pull a c e pairing z w t).chordLabels) :
      i ∈ W.arrows ∪ W.chordLabels ∨ i = z ∨ i = w := by
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with hi | hi
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_of_mem_erase hi))
      · rcases (show i = a ∨ i = z ∨ i = w by simpa using ht hi) with rfl | h
        · exact Or.inl (Finset.mem_union_left _ ha)
        · exact Or.inr h
    · exact Or.inl (Finset.mem_union_right _ h)
  have neq (i : ℕ) (hi : i ∈ W.arrows ∪ W.chordLabels) :
      i ≠ z ∧ i ≠ w ∧ i ≠ u ∧ i ≠ v :=
    ⟨fun g => hz (g ▸ hi),fun g => hw (g ▸ hi),fun g => hu (g ▸ hi),fun g => hv (g ▸ hi)⟩
  refine ⟨?_,hfc,?_,?_,?_⟩
  · change (W.arrows.erase a ∪ t).image r = W.arrows.erase a ∪ t.image r
    rw [Finset.image_union,hfa]
  · intro i hi b
    change (W.pull a c e pairing z w t).pos (i,b) = (W.pull a c e pairing u v (t.image r)).pos (r i,b)
    rcases classify i hi with h | rfl | rfl
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := neq i h
      simp [pull,fixed i h,h₁,h₂,h₃,h₄]
    · simp [pull,rz]
    · simp [pull,rw',Ne.symm hzw,Ne.symm huv]
  · intro i hi
    change (W.pull a c e pairing z w t).forward i = (W.pull a c e pairing u v (t.image r)).forward (r i)
    rcases classify i (Finset.mem_union_left _ hi) with h | rfl | rfl
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := neq i h
      simp [pull,fixed i h,h₁,h₂,h₃,h₄]
    · simp [pull,rz]
    · simp [pull,rw']
  · intro i hi
    change pullSign old z w su sv i = pullSign old u v su sv (r i)
    rcases classify i hi with h | rfl | rfl
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := neq i h
      simp [pullSign,fixed i h,h₁,h₂,h₃,h₄]
    · simp [pullSign,rz]
    · simp [pullSign,rw',Ne.symm hzw,Ne.symm huv]

end
end KnotRemanence.GPVPositionedWord.FreshPackets
