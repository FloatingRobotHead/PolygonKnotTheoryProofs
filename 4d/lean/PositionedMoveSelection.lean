module

public import KnotRemanence.GPVPositionedReduction
@[expose] public section
namespace KnotRemanence.GPVPositionedWord

noncomputable section
open Finset

variable {W V : GPVPositionedWord}

/-- Membership in the finite carrier on which positions have geometric meaning. -/
def Active (W : GPVPositionedWord) (a : ℕ) : Prop := a ∈ W.arrows ∨ a ∈ W.chordLabels

def FirstMove.anchor : FirstMove W → ℕ
  | .arrow a .. => a
  | .chord _ c .. => c

def FirstMove.pivot : FirstMove W → ℕ
  | .arrow a .. => a
  | .chord a .. => a

theorem FirstMove.anchor_active (m : FirstMove W) : W.Active m.anchor := by
  cases m with
  | arrow a ha _ _ => exact Or.inl ha
  | chord a c e ha hc _ _ _ => exact Or.inr hc

theorem FirstMove.anchor_bad (m : FirstMove W) : W.BadPosition (W.pos (m.anchor,false)) := by
  cases m with
  | arrow a ha hb _ => exact Or.inl ⟨a,ha,hb,rfl⟩
  | chord a c e ha hc hb hi _ =>
    refine Or.inr ⟨c,hc,rfl,a,ha,e,hb,?_⟩
    intro q hq
    obtain ⟨⟨k,b⟩,hk,rfl⟩ := Finset.mem_image.mp hq
    exact hi k (Or.inr (Finset.mem_product.mp hk).1) b

theorem FirstMove.first_le (m : FirstMove W) {n : ℕ} (h : W.BadPosition n) :
    W.pos (m.anchor,false) ≤ n := by
  cases m with
  | arrow _ _ _ first => exact first n h
  | chord _ _ _ _ _ _ _ first => exact first n h

theorem FirstMove.anchor_eq (ho : W.Ordered) (m n : FirstMove W) : m.anchor = n.anchor := by
  exact congrArg Prod.fst (ho.2.1 (x₁ := (m.anchor,false)) (x₂ := (n.anchor,false))
    m.anchor_active n.anchor_active (le_antisymm (m.first_le n.anchor_bad) (n.first_le m.anchor_bad)))

/-- The two predecessor certificates force equality of the *endpoint* used
for a chord pull, including its early/late bit. -/
private theorem predecessor_unique (ho : W.Ordered) {a b c : ℕ} {e f : Bool}
    (ha : W.Active a) (hb : W.Active b)
    (h₁ : W.pos (a,e) < W.pos (c,false)) (h₂ : W.pos (b,f) < W.pos (c,false))
    (i₁ : ∀ k, W.Active k → ∀ g, ¬ (W.pos (a,e) < W.pos (k,g) ∧ W.pos (k,g) < W.pos (c,false)))
    (i₂ : ∀ k, W.Active k → ∀ g, ¬ (W.pos (b,f) < W.pos (k,g) ∧ W.pos (k,g) < W.pos (c,false))) :
    (a,e) = (b,f) := by
  apply ho.2.1 (x₁ := (a,e)) (x₂ := (b,f)) ha hb
  exact le_antisymm (le_of_not_gt (fun h => i₂ a ha e ⟨h,h₁⟩))
    (le_of_not_gt (fun h => i₁ b hb f ⟨h,h₂⟩))

/-- On an ordered word the choice in the released reduction is unique,
including which incident endpoint moves past which chord. -/
theorem firstMove_subsingleton (ho : W.Ordered) : Subsingleton (FirstMove W) := by
  constructor
  intro m n
  have h := m.anchor_eq ho n
  cases m with
  | arrow a ha hb hf =>
    cases n with
    | arrow b _ _ _ => change a = b at h; subst b; rfl
    | chord b c e _ hc _ _ _ => change a = c at h; subst c; exact (ho.separate ha hc).elim
  | chord a c e ha hc h₁ i₁ hf =>
    cases n with
    | arrow b hb _ _ => change c = b at h; subst b; exact (ho.separate hb hc).elim
    | chord b k f hb _ h₂ i₂ _ =>
      change c = k at h
      subst k
      have he := predecessor_unique ho (Or.inl ha) (Or.inl hb) h₁ h₂ i₁ i₂
      cases he
      rfl

def keepArrows (W : GPVPositionedWord) (s : Finset ℕ) : GPVPositionedWord :=
  { W with arrows := W.arrows ∩ s }

theorem keepArrows_ordered (ho : W.Ordered) (s : Finset ℕ) : (W.keepArrows s).Ordered := by
  have inc (b : ℕ) : (W.keepArrows s).Active b → W.Active b :=
    Or.imp (fun h => (Finset.mem_inter.mp h).1) id
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun a h => ?_),
    fun i hi j hj => ho.2.1 (x₁ := i) (x₂ := j) (inc _ hi) (inc _ hj),
    fun a ha => ho.2.2 _ (inc _ ha)⟩
  exact ho.separate (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1 (Finset.mem_inter.mp h).2

theorem badPosition_of_keepArrows (s : Finset ℕ) {n : ℕ} :
    (W.keepArrows s).BadPosition n → W.BadPosition n := by
  rintro (⟨a,ha,hb,h⟩ | ⟨c,hc,h,a,ha,e,he,hno⟩)
  · exact Or.inl ⟨a,(Finset.mem_inter.mp ha).1,hb,h⟩
  · exact Or.inr ⟨c,hc,h,a,(Finset.mem_inter.mp ha).1,e,he,hno⟩

theorem terminal_keepArrows (h : W.Terminal) (s : Finset ℕ) : (W.keepArrows s).Terminal :=
  fun n hn => h n (badPosition_of_keepArrows s hn)

/-- In the affected part of the subset sum, the old pivot survives. Its
predecessor and first-obstruction certificates remain valid after deletion. -/
def FirstMove.keep (m : FirstMove W) (s : Finset ℕ) (hs : m.pivot ∈ s) :
    FirstMove (W.keepArrows s) :=
  match m with
  | .arrow a ha hb hf => .arrow a (Finset.mem_inter.mpr ⟨ha,hs⟩) hb
      (fun n h => hf n (badPosition_of_keepArrows s h))
  | .chord a c e ha hc h i hf => .chord a c e (Finset.mem_inter.mpr ⟨ha,hs⟩) hc h
      (fun b hb => i b (hb.imp (fun g => (Finset.mem_inter.mp g).1) id))
      (fun n hb => hf n (badPosition_of_keepArrows s hb))

/-- This is the witness selected by the reduction itself, at every retained
pivot. Consequently all signed branch lists agree for fixed move parameters. -/
theorem chosen_keep_eq (ho : W.Ordered) (m : FirstMove W) (s : Finset ℕ) (hs : m.pivot ∈ s)
    (hn : ¬ (W.keepArrows s).Terminal) :
    Classical.choice ((W.keepArrows s).exists_firstMove hn) = m.keep s hs :=
  (firstMove_subsingleton (keepArrows_ordered ho s)).elim _ _

theorem FirstMove.nonterminal_of_move (m : FirstMove W) : ¬ W.Terminal :=
  fun h => h _ m.anchor_bad

/-- Expands the actual step with any supplied witness, eliminating the
opaque choice from the released definition. -/
theorem reduction_step_of_firstMove (m : FirstMove W) (ho : W.Ordered)
    (d : ℕ) (all : Bool) (coeff : GPVPositionedWord → ℕ → ℤ)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool) :
    (reduction d all coeff pairing).step ⟨W,ho⟩ =
      m.branches ho d all (coeff W) (pairing W) := by
  classical
  simp only [reduction,dite_eq_right m.nonterminal_of_move]
  rw [(firstMove_subsingleton ho).elim (Classical.choice (W.exists_firstMove m.nonterminal_of_move)) m]

end
end KnotRemanence.GPVPositionedWord
