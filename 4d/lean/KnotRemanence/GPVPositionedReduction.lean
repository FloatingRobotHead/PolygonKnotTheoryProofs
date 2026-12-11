module

public import KnotRemanence.GPVPullOrder

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

namespace GPVPositionedWord

def Terminal (W : GPVPositionedWord) : Prop :=
  ∀ n, ¬ W.BadPosition n

/-- The selected obstruction records the first bad position. For a chord,
it also records the arrow endpoint immediately preceding that chord. -/
inductive FirstMove (W : GPVPositionedWord) : Type
  | arrow (a : ℕ) (ha : a ∈ W.arrows) (backward : W.forward a = false)
      (first : ∀ n, W.BadPosition n → W.pos (a,false) ≤ n)
  | chord (a c : ℕ) (e : Bool) (ha : a ∈ W.arrows) (hc : c ∈ W.chordLabels)
      (before : W.pos (a,e) < W.pos (c,false))
      (immediate : ∀ b, b ∈ W.arrows ∨ b ∈ W.chordLabels → ∀ f : Bool,
        ¬ (W.pos (a,e) < W.pos (b,f) ∧ W.pos (b,f) < W.pos (c,false)))
      (first : ∀ n, W.BadPosition n → W.pos (c,false) ≤ n)

theorem exists_firstMove (W : GPVPositionedWord) (h : ¬ W.Terminal) :
    Nonempty (FirstMove W) := by
  classical
  have hex : ∃ n, W.BadPosition n := by simpa [Terminal] using h
  let n := Nat.find hex
  have hfirst : ∀ p, W.BadPosition p → n ≤ p := fun _ => Nat.find_min' hex
  rcases Nat.find_spec hex with ⟨a,ha,hb,hn⟩ | ⟨c,hc,hn,a,ha,e,hbefore,hno⟩
  · exact ⟨.arrow a ha hb (fun p hp => hn ▸ hfirst p hp)⟩
  · change W.pos (c,false) = n at hn
    have hcfirst : ∀ p, W.BadPosition p → W.pos (c,false) ≤ p := by
      rw [hn]
      exact hfirst
    let P := fun m => m < n ∧ ∃ b ∈ W.arrows, ∃ f : Bool, W.pos (b,f) = m
    have hp : P (W.pos (a,e)) := ⟨hbefore,a,ha,e,rfl⟩
    let m := Nat.findGreatest P n
    have hmax : ∀ k ≤ n, P k → k ≤ m := fun _ hk hp => Nat.le_findGreatest hk hp
    obtain ⟨hm, b,hb,f,hbm⟩ := Nat.findGreatest_spec hbefore.le hp
    change m < n at hm
    change W.pos (b,f) = m at hbm
    refine ⟨.chord b c f hb hc (by rw [hbm,hn]; exact hm) ?_ hcfirst⟩
    intro k hk g hg
    rw [hbm,hn] at hg
    rcases hk with hk | hk
    · have hle := hmax _ hg.2.le ⟨hg.2,k,hk,g,rfl⟩
      omega
    · have ham := hmax _ hbefore.le hp
      exact hno _ (W.chordPosition_mem hk g) ⟨by omega,hg.2⟩

def reverse (W : GPVPositionedWord) (a : ℕ) : GPVPositionedWord :=
  { W with forward := Function.update W.forward a true }

def singularize (W : GPVPositionedWord) (a : ℕ) : GPVPositionedWord :=
  { W with chordLabels := insert a W.chordLabels, arrows := W.arrows.erase a }

theorem reverse_ordered {W : GPVPositionedWord} (ho : W.Ordered) (a : ℕ) :
    (W.reverse a).Ordered := ho

theorem singularize_ordered {W : GPVPositionedWord} (ho : W.Ordered)
    {a : ℕ} (ha : a ∈ W.arrows) : (W.singularize a).Ordered := by
  have hback (b : ℕ) :
      b ∈ (W.singularize a).arrows ∨ b ∈ (W.singularize a).chordLabels →
        b ∈ W.arrows ∨ b ∈ W.chordLabels := by
    simp only [singularize,Finset.mem_erase,Finset.mem_insert]
    rintro (⟨_,hb⟩ | rfl | hb)
    · exact Or.inl hb
    · exact Or.inl ha
    · exact Or.inr hb
  refine ⟨?_,?_,?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    simp only [singularize,Finset.mem_inter,Finset.mem_erase,Finset.mem_insert] at hb
    exact hb.2.elim hb.1.1 (ho.separate hb.1.2)
  · exact fun _ hi _ hj h => ho.2.1 (hback _ hi) (hback _ hj) h
  · exact fun _ hb => ho.2.2 _ (hback _ hb)

theorem earlier_singularize {W : GPVPositionedWord} (ho : W.Ordered)
    {d a : ℕ} (ha : a ∈ W.arrows) (hcap : W.chordLabels.card < d) :
    GPVGapWord.Earlier d (W.singularize a).gaps W.gaps := by
  apply GPVGapWord.earlier_of_more_chords _ hcap
  change W.chordLabels.card < (insert a W.chordLabels).card
  rw [Finset.card_insert_of_notMem (ho.separate ha)]
  omega

def fresh (W : GPVPositionedWord) : ℕ :=
  (W.arrows ∪ W.chordLabels).sup id + 1

theorem fresh_not_mem (W : GPVPositionedWord) (offset : ℕ) :
    W.fresh + offset ∉ W.arrows ∪ W.chordLabels := by
  intro h
  have hle := Finset.le_sup (f := id) h
  simp only [id_eq] at hle
  unfold fresh at hle
  omega

/-- The full packet alone is the ordinary reduction. The nonempty
subpackets are the seven terms of the arrow-diagram reduction. -/
def packetChoices (allSubpackets : Bool) (a u v : ℕ) : Finset (Finset ℕ) :=
  if allSubpackets then ({a,u,v} : Finset ℕ).powerset.erase ∅ else {{a,u,v}}

theorem mem_packetChoices_subset {all : Bool} {a u v : ℕ} {t : Finset ℕ}
    (ht : t ∈ packetChoices all a u v) : t ⊆ {a,u,v} := by
  cases all <;> simp [packetChoices] at ht
  · simp [ht]
  · exact ht.2

theorem card_packetChoices (a u v : ℕ) (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v) :
    (packetChoices false a u v).card = 1 ∧ (packetChoices true a u v).card = 7 := by
  constructor
  · simp [packetChoices]
  · have hn : a ∉ ({u,v} : Finset ℕ) := by simp [hau,hav]
    simp [packetChoices,Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_insert_of_notMem hn,Finset.card_insert_of_notMem (show u ∉ ({v} : Finset ℕ) by simp [huv])]

abbrev OrderedWord := {W : GPVPositionedWord // W.Ordered}

/-- The sign functional supplies the coefficient of the singular
resolution. Pairing specifies the orientation of the local pull chart.
Neither choice affects termination. -/
def FirstMove.branches {W : GPVPositionedWord} (m : FirstMove W) (ho : W.Ordered)
    (d : ℕ) (allSubpackets : Bool) (arrowCoeff : ℕ → ℤ)
    (pairing : ℕ → ℕ → Bool → Bool) : List (ℤ × OrderedWord) :=
  match m with
  | .arrow a ha _ _ =>
    (1, ⟨W.reverse a,reverse_ordered ho a⟩) ::
      (if W.chordLabels.card < d then
        [(arrowCoeff a,⟨W.singularize a,singularize_ordered ho ha⟩)] else [])
  | .chord a c e ha hc hb hi _ =>
    let u := W.fresh
    let v := W.fresh + 1
    ((packetChoices allSubpackets a u v).attach.toList).map fun t =>
      (1,⟨W.pull a c e (pairing a c e) u v t.1, pull_ordered W ho ha hc
        (W.fresh_not_mem 0) (W.fresh_not_mem 1) (by omega) (mem_packetChoices_subset t.2) hb
        (fun h => by subst e; exact ho.tail_remote_after ha hc hb hi)⟩)

theorem FirstMove.branches_earlier {W : GPVPositionedWord} (m : FirstMove W) (ho : W.Ordered)
    (d : ℕ) (allSubpackets : Bool) (coeff : ℕ → ℤ) (pairing : ℕ → ℕ → Bool → Bool)
    (b : ℤ × OrderedWord) (hb : b ∈ m.branches ho d allSubpackets coeff pairing) :
    GPVGapWord.Earlier d b.2.1.gaps W.gaps := by
  classical
  cases m with
  | arrow a ha hback hfirst =>
    unfold FirstMove.branches at hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact W.first_arrow_reverses ho ha hback hfirst
    · split at hm
      next hcap =>
        have he := List.mem_singleton.mp hm
        subst b
        exact earlier_singularize ho ha hcap
      next => simp at hm
  | chord a c e ha hc hb' him hfirst =>
    unfold FirstMove.branches at hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    exact W.earlier_placed_pull ho ha hc (W.fresh_not_mem 0) (W.fresh_not_mem 1)
      (mem_packetChoices_subset t.2) hb' him hfirst

theorem mem_packetChoices_nonempty {all : Bool} {a u v : ℕ} {t : Finset ℕ}
    (ht : t ∈ packetChoices all a u v) : t.Nonempty := by
  cases all <;> simp [packetChoices] at ht
  · rw [ht]
    exact ⟨a,Finset.mem_insert_self _ _⟩
  · exact Finset.nonempty_iff_ne_empty.mpr ht.1

theorem packetChoices_nonempty (all : Bool) (a u v : ℕ) :
    (packetChoices all a u v).Nonempty := by
  cases all
  · exact ⟨{a,u,v},by simp [packetChoices]⟩
  · exact ⟨{a,u,v},by simp [packetChoices]⟩

def degree (W : GPVPositionedWord) : ℕ := W.chordLabels.card + W.arrows.card

theorem FirstMove.branches_nonempty {W : GPVPositionedWord} (m : FirstMove W)
    (ho : W.Ordered) (d : ℕ) (all : Bool) (coeff : ℕ → ℤ)
    (pairing : ℕ → ℕ → Bool → Bool) :
    m.branches ho d all coeff pairing ≠ [] := by
  cases m with
  | arrow => simp [FirstMove.branches]
  | chord a c e ha hc hb hi hf =>
    have hne := packetChoices_nonempty all a W.fresh (W.fresh + 1)
    simp [FirstMove.branches,Finset.nonempty_iff_ne_empty.mp hne]

theorem FirstMove.branches_preserve_degree_and_budget {W : GPVPositionedWord}
    (m : FirstMove W) (ho : W.Ordered) (d : ℕ) (all : Bool) (coeff : ℕ → ℤ)
    (pairing : ℕ → ℕ → Bool → Bool) (hW : W.chordLabels.card ≤ d)
    (b : ℤ × OrderedWord) (hb : b ∈ m.branches ho d all coeff pairing) :
    W.degree ≤ b.2.1.degree ∧ b.2.1.chordLabels.card ≤ d := by
  classical
  cases m with
  | arrow a ha hback hfirst =>
    unfold FirstMove.branches at hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact ⟨le_rfl,hW⟩
    · split at hm
      next hcap =>
        have he := List.mem_singleton.mp hm
        subst b
        have hc := Finset.card_insert_of_notMem (ho.separate ha)
        have har := Finset.card_erase_add_one ha
        simp only [degree,singularize]
        omega
      next => simp at hm
  | chord a c e ha hc hb' him hfirst =>
    unfold FirstMove.branches at hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    refine ⟨?_,hW⟩
    have hne := mem_packetChoices_nonempty t.2
    have hsub := mem_packetChoices_subset t.2
    obtain ⟨x,hx⟩ := hne
    have hx' : x ∉ W.arrows.erase a := by
      rcases (Finset.mem_insert.mp (hsub hx)) with rfl | hx'
      · exact Finset.notMem_erase _ _
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact fun h => W.fresh_not_mem 0 (Finset.mem_union.mpr (Or.inl (Finset.mem_of_mem_erase h)))
        · have he : x = W.fresh + 1 := Finset.mem_singleton.mp hx''
          subst x
          exact fun h => W.fresh_not_mem 1 (Finset.mem_union.mpr (Or.inl (Finset.mem_of_mem_erase h)))
    have hss : insert x (W.arrows.erase a) ⊆ W.arrows.erase a ∪ t.1 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_union.mpr (Or.inr hx)
      · exact Finset.mem_union.mpr (Or.inl hy)
    have hcard := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hx',Finset.card_erase_add_one ha] at hcard
    exact Nat.add_le_add_left hcard _

/-- Both finite expansion operators use the same well-founded rank. Each
recursive call starts again on a valid positioned word, with a fresh pair
of labels available whenever needed. The terminal test only checks the
word for obstructions. -/
def reduction (d : ℕ) (allSubpackets : Bool)
    (arrowCoeff : GPVPositionedWord → ℕ → ℤ)
    (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool) :
    DiagramReduction OrderedWord := by
  classical
  exact {
    descending W := W.1.Terminal
    step W := if h : W.1.Terminal then [] else
      (Classical.choice (W.1.exists_firstMove h)).branches W.2 d allSubpackets
        (arrowCoeff W.1) (pairing W.1)
    earlier V W := GPVGapWord.Earlier d V.1.gaps W.1.gaps
    wf := InvImage.wf (fun W : OrderedWord => W.1.gaps) (GPVGapWord.earlier_wf d)
    step_earlier W hn b hb := by
      rw [dite_eq_right hn] at hb
      exact FirstMove.branches_earlier _ W.2 _ _ _ _ b hb }

theorem reduction_step_empty_iff (d : ℕ) (all : Bool)
    (coeff : GPVPositionedWord → ℕ → ℤ) (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (W : OrderedWord) : (reduction d all coeff pairing).step W = [] ↔ W.1.Terminal := by
  classical
  simp only [reduction]
  by_cases h : W.1.Terminal
  · simp [h]
  · simp only [h,iff_false]
    exact FirstMove.branches_nonempty _ W.2 _ _ _ _

theorem reduction_step_preserves_degree_and_budget (d : ℕ) (all : Bool)
    (coeff : GPVPositionedWord → ℕ → ℤ) (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (W : OrderedWord) (hW : W.1.chordLabels.card ≤ d) (b : ℤ × OrderedWord)
    (hb : b ∈ (reduction d all coeff pairing).step W) :
    W.1.degree ≤ b.2.1.degree ∧ b.2.1.chordLabels.card ≤ d := by
  classical
  simp only [reduction] at hb
  split at hb
  next => simp at hb
  next => exact FirstMove.branches_preserve_degree_and_budget _ W.2 _ _ _ _ hW _ hb

def Follows (M : DiagramReduction OrderedWord) (V W : OrderedWord) : Prop :=
  ∃ n : ℤ, (n,V) ∈ M.step W

theorem reduction_follows_wf (d : ℕ) (all : Bool)
    (coeff : GPVPositionedWord → ℕ → ℤ) (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool) :
    WellFounded (Follows (reduction d all coeff pairing)) := by
  let M := reduction d all coeff pairing
  apply Subrelation.wf (r := M.earlier) _ M.wf
  intro V W h
  obtain ⟨n,hn⟩ := h
  have hnt : ¬ M.descending W := by
    intro ht
    have he := (reduction_step_empty_iff d all coeff pairing W).mpr ht
    change (n,V) ∈ (reduction d all coeff pairing).step W at hn
    simp [he] at hn
  exact M.step_earlier W hnt (n,V) hn

/-- Every input admits a finite branch ending at a word with no bad
fragment. The branch relation is well founded, so the conclusion also
holds for any already chosen finite branch continued by the same rule. -/
theorem reduction_reaches_terminal (d : ℕ) (all : Bool)
    (coeff : GPVPositionedWord → ℕ → ℤ) (pairing : GPVPositionedWord → ℕ → ℕ → Bool → Bool)
    (W : OrderedWord) :
    ∃ V : OrderedWord, V.1.Terminal ∧
      Relation.ReflTransGen (fun W V => Follows (reduction d all coeff pairing) V W) W V := by
  let M := reduction d all coeff pairing
  induction W using (reduction_follows_wf d all coeff pairing).induction with
  | h W ih =>
    by_cases h : W.1.Terminal
    · exact ⟨W,h,.refl⟩
    · have hne : M.step W ≠ [] := fun he => h ((reduction_step_empty_iff d all coeff pairing W).mp he)
      obtain ⟨⟨n,V⟩,_,he⟩ := List.exists_cons_of_ne_nil hne
      have hV : Follows M V W := ⟨n,by simp [he]⟩
      obtain ⟨Z,hZ,hpath⟩ := ih V hV
      exact ⟨Z,hZ,Relation.ReflTransGen.head hV hpath⟩

end GPVPositionedWord
end
end KnotRemanence
