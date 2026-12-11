module

public import KnotRemanence.GPVTermination
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

/-- An endpoint is in gap (i) when (i) chord endpoints precede it.
Number the chord endpoints from zero, so a head cut at endpoint (i)
is preceded by precisely the arrow ends in gaps at most (i).
The gap data forget the relative order of arrows within a gap. -/
structure GPVGapWord where
  chords : ℕ
  cuts : Finset ℕ
  arrows : Finset ℕ
  gap : ℕ → Bool → ℕ
  forward : ℕ → Bool

namespace GPVGapWord
variable {W V : GPVGapWord}

def backward (W : GPVGapWord) : Finset ℕ :=
  W.arrows.filter (fun a => W.forward a = false)

def Occupied (W : GPVGapWord) (k : ℕ) : Prop :=
  ∃ a ∈ W.arrows, ∃ e : Bool, W.gap a e = k

/-- A cut is pending if the scan has an obstruction at or before it. -/
def pending (W : GPVGapWord) : Finset ℕ := by
  classical
  exact W.cuts.filter (fun k =>
    (∃ a ∈ W.backward, W.gap a false ≤ k) ∨
      ∃ j ∈ W.cuts, j ≤ k ∧ W.Occupied j)

theorem mem_pending (W : GPVGapWord) (k : ℕ) :
    k ∈ W.pending ↔ k ∈ W.cuts ∧
      ((∃ a ∈ W.backward, W.gap a false ≤ k) ∨
        ∃ j ∈ W.cuts, j ≤ k ∧ W.Occupied j) := by
  classical
  simp [pending]

def prefixEnds (W : GPVGapWord) (head : Bool) : Finset ℕ := by
  classical
  exact W.arrows.filter (fun a => ∀ k ∈ W.pending, W.gap a (W.forward a == head) ≤ k)

def atCut (W : GPVGapWord) (head : Bool) (c : ℕ) : Finset ℕ :=
  W.arrows.filter (fun a => W.gap a (W.forward a == head) ≤ c)

theorem prefix_eq_atCut (hc : c ∈ W.pending)
    (hle : ∀ k ∈ W.pending, c ≤ k) (head : Bool) : W.prefixEnds head = W.atCut head c := by
  ext a
  simp only [prefixEnds, atCut, mem_filter]
  exact and_congr_right (fun _ =>
    ⟨fun h => h c hc,fun h k hk => h.trans (hle k hk)⟩)

def rank (d : ℕ) (W : GPVGapWord) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (d - W.chords, W.pending.card, (W.prefixEnds true).card, (W.prefixEnds false).card,
    W.backward.card)

def Earlier (d : ℕ) (V W : GPVGapWord) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))
    (V.rank d) (W.rank d)

theorem earlier_wf (d : ℕ) : WellFounded (Earlier d) :=
  InvImage.wf (rank d) (Nat.lt_wfRel.wf.prod_lex (Nat.lt_wfRel.wf.prod_lex
    (Nat.lt_wfRel.wf.prod_lex (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf))))

theorem earlier_of_more_chords {d : ℕ} (hlt : W.chords < V.chords) (hcap : W.chords < d) :
    Earlier d V W := by
  unfold Earlier rank
  exact Prod.Lex.left _ _ (by omega)

theorem earlier_of_pending {d : ℕ} (hchords : V.chords = W.chords)
    (hp : V.pending ⊂ W.pending) : Earlier d V W := by
  unfold Earlier rank
  rw [hchords]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (Finset.card_lt_card hp))

theorem earlier_of_prefix {d : ℕ} (hchords : V.chords = W.chords)
    (hp : V.pending = W.pending)
    (hpre : Prod.Lex (· < ·) (· < ·)
      ((V.prefixEnds true).card, (V.prefixEnds false).card)
      ((W.prefixEnds true).card, (W.prefixEnds false).card)) : Earlier d V W := by
  unfold Earlier rank
  rw [hchords,hp]
  apply Prod.Lex.right
  apply Prod.Lex.right
  rcases Prod.lex_iff.mp hpre with h | ⟨he,h⟩
  · exact Prod.Lex.left _ _ h
  · dsimp at he h
    rw [he]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ h)

theorem earlier_of_backward {d : ℕ} (hchords : V.chords = W.chords)
    (hp : V.pending = W.pending) (hh : V.prefixEnds true = W.prefixEnds true)
    (ht : V.prefixEnds false = W.prefixEnds false) (hb : V.backward.card < W.backward.card) :
    Earlier d V W := by
  unfold Earlier rank
  rw [hchords,hp,hh,ht]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ hb)))

/-- Reverse a bad arrow while preserving its two locations and its label. -/
def flip (W : GPVGapWord) (a : ℕ) : GPVGapWord :=
  { W with forward := Function.update W.forward a true }

theorem backward_flip (W : GPVGapWord) (a : ℕ) :
    (W.flip a).backward = W.backward.erase a := by
  ext b
  simp only [backward,mem_erase,mem_filter]
  by_cases h : b = a
  · subst b
    simp [flip, Function.update_self]
  · simp [flip,h,Function.update_of_ne]

/-- Reversing a backward arrow cannot introduce a pending cut. If the
pending cuts stay fixed, the head leaves the prefix or both counters
stay fixed and the backward arrow disappears. -/
theorem earlier_flip {d : ℕ} (ha : a ∈ W.backward)
    (hfirst : ∀ k ∈ W.pending, W.gap a false ≤ k) :
    Earlier d (W.flip a) W := by
  classical
  let V := W.flip a
  have hc : V.chords = W.chords := rfl
  have hb : V.backward = W.backward.erase a := backward_flip W a
  have hp : V.pending ⊆ W.pending := by
    intro k hk
    rw [mem_pending] at hk ⊢
    exact ⟨hk.1, hk.2.imp
      (fun ⟨b,hb',h⟩ => ⟨b,Finset.mem_of_mem_erase (hb ▸ hb'),h⟩) id⟩
  by_cases he : V.pending = W.pending
  · have hf : W.forward a = false := (Finset.mem_filter.mp ha).2
    have har : a ∈ W.arrows := (Finset.mem_filter.mp ha).1
    have htail : a ∈ (W.flip a).prefixEnds false := by
      change a ∈ V.prefixEnds false
      simp only [prefixEnds,Finset.mem_filter,he]
      simpa [V,flip,har,Function.update_self] using hfirst
    have hother (head : Bool) (b : ℕ) (hne : b ≠ a) :
        b ∈ V.prefixEnds head ↔ b ∈ W.prefixEnds head := by
      simp only [prefixEnds,Finset.mem_filter,he]
      simp [V,flip,hne,Function.update_of_ne]
    have hva : a ∈ V.prefixEnds true ↔ ∀ k ∈ W.pending, W.gap a true ≤ k := by
      simp only [prefixEnds,Finset.mem_filter,he]
      simp [V,flip,har,Function.update_self]
    have hwa : a ∈ W.prefixEnds true := by simpa [prefixEnds,har,hf] using hfirst
    by_cases hlast : ∀ k ∈ W.pending, W.gap a true ≤ k
    · have hh : V.prefixEnds true = W.prefixEnds true := by
        ext b
        by_cases h : b = a
        · subst b
          exact iff_of_true (hva.mpr hlast) hwa
        · exact hother true b h
      have ht : V.prefixEnds false = W.prefixEnds false := by
        ext b
        by_cases h : b = a
        · subst b
          exact iff_of_true htail (by simpa [prefixEnds,har,hf] using hlast)
        · exact hother false b h
      exact earlier_of_backward hc he hh ht (by rw [hb]; exact card_erase_lt_of_mem ha)
    · have hh : V.prefixEnds true = (W.prefixEnds true).erase a := by
        ext b
        by_cases h : b = a
        · subst b
          simp [hva,hlast]
        · simpa [h] using hother true b h
      apply earlier_of_prefix hc he
      rw [hh]
      exact Prod.Lex.left _ _ (card_erase_lt_of_mem hwa)
  · exact earlier_of_pending hc (Finset.ssubset_iff_subset_ne.mpr ⟨hp,he⟩)

/-- The scan encounters the bad chord before any other obstruction.
A backward arrow in the same gap would come before the chord itself. -/
structure FirstPull (W : GPVGapWord) (a : ℕ) (e : Bool) (c : ℕ) : Prop where
  pivot : a ∈ W.arrows
  forward : W.forward a = true
  atCut : W.gap a e = c
  cut : c ∈ W.cuts
  first : ∀ k ∈ W.pending, c ≤ k
  remoteAfterTail : e = false → c < W.gap a true

/-- The effect on the gaps of retaining any part of a chord-pull packet.
Old arrows other than the pivot are untouched. The pivot may be
omitted. Each fresh endpoint lies in the remote gap or past the cut. -/
structure PullBranch (W V : GPVGapWord) (a : ℕ) (e : Bool) (c : ℕ) : Prop where
  chords : V.chords = W.chords
  cuts : V.cuts = W.cuts
  passive : ∀ b ≠ a, b ∈ W.arrows → b ∈ V.arrows ∧
    V.forward b = W.forward b ∧ ∀ f, V.gap b f = W.gap b f
  pivot : a ∈ V.arrows → V.forward a = W.forward a ∧
    c < V.gap a e ∧ V.gap a (!e) = W.gap a (!e)
  fresh : ∀ b ∈ V.arrows, b ∉ W.arrows →
    (∀ f, V.gap b f = W.gap a (!e) ∨ c < V.gap b f) ∧
    c < V.gap b true ∧ (e = true → V.forward b = true)

theorem FirstPull.mem_pending (h : FirstPull W a e c) : c ∈ W.pending :=
  (W.mem_pending _).mpr ⟨h.cut,Or.inr ⟨c,h.cut,le_rfl,a,h.pivot,e,h.atCut⟩⟩

/-- Before the old first obstruction, a new endpoint can only occur in
the already occupied gap of the remote end of the old pivot. -/
theorem PullBranch.pending_subset (h : FirstPull W a e c)
    (m : PullBranch W V a e c) : V.pending ⊆ W.pending := by
  intro k hk
  by_cases hc : c ≤ k
  · have hk' := ((V.mem_pending k).mp hk).1
    rw [m.cuts] at hk'
    exact (W.mem_pending k).mpr ⟨hk',Or.inr ⟨c,h.cut,hc,a,h.pivot,e,h.atCut⟩⟩
  · have hkc : k < c := by omega
    obtain ⟨hk,hkbad⟩ := (V.mem_pending k).mp hk
    rw [m.cuts] at hk
    refine (W.mem_pending k).mpr ⟨hk,?_⟩
    rcases hkbad with ⟨b,hb,hbcut⟩ | ⟨j,hj,hjk,b,hb,f,hgap⟩
    · obtain ⟨hb,hback⟩ := Finset.mem_filter.mp hb
      by_cases hba : b = a
      · subst b
        have he := (m.pivot hb).1.trans h.forward
        simp [he] at hback
      · by_cases hbw : b ∈ W.arrows
        · obtain ⟨_,hforward,hgap⟩ := m.passive b hba hbw
          exact Or.inl ⟨b,Finset.mem_filter.mpr ⟨hbw,hforward.symm.trans hback⟩,
            (hgap false) ▸ hbcut⟩
        · obtain ⟨hg,_,hdir⟩ := m.fresh b hb hbw
          cases ee : e
          · have hr := h.remoteAfterTail ee
            rcases hg false with h' | h'
            · simp only [ee,Bool.not_false] at h'
              omega
            · omega
          · have h' := hdir ee
            simp [h'] at hback
    · rw [m.cuts] at hj
      refine Or.inr ⟨j,hj,hjk,?_⟩
      by_cases hba : b = a
      · subst b
        obtain ⟨_,hmove,hother⟩ := m.pivot hb
        by_cases hfe : f = e
        · rw [hfe] at hgap
          omega
        · have hf : f = !e := by cases f <;> cases e <;> simp_all
          exact ⟨a,h.pivot,!e,hother.symm.trans (hf ▸ hgap)⟩
      · by_cases hbw : b ∈ W.arrows
        · exact ⟨b,hbw,f,((m.passive b hba hbw).2.2 f).symm.trans hgap⟩
        · rcases (m.fresh b hb hbw).1 f with he | hgt
          · exact ⟨a,h.pivot,!e,he.symm.trans hgap⟩
          · omega

/-- In either pull case the heads before the cut consist exactly of the
old heads with the pivot removed. In the tail case this also holds for
the tails. -/
theorem PullBranch.atCut_eq_erase (h : FirstPull W a e c)
    (m : PullBranch W V a e c) (head : Bool) (hcase : head = true ∨ e = false) :
    V.atCut head c = (W.atCut head c).erase a := by
  ext b
  simp only [atCut,Finset.mem_filter,Finset.mem_erase]
  constructor
  · rintro ⟨hb,hpre⟩
    by_cases hba : b = a
    · subst b
      obtain ⟨hfor,hmove,hother⟩ := m.pivot hb
      rw [hfor,h.forward] at hpre
      cases ee : e
      · have hr := h.remoteAfterTail ee
        cases head <;> simp_all <;> omega
      · cases head <;> simp_all <;> omega
    · refine ⟨hba,?_⟩
      by_cases hbw : b ∈ W.arrows
      · obtain ⟨_,hfor,hgap⟩ := m.passive b hba hbw
        rw [hfor,hgap] at hpre
        exact ⟨hbw,hpre⟩
      · obtain ⟨hg,hhead,hfor⟩ := m.fresh b hb hbw
        rcases hcase with hh | he
        · subst head
          cases ee : e
          · rcases hg (V.forward b == true) with hy | hy
            · simp only [ee,Bool.not_false] at hy
              have hr := h.remoteAfterTail ee
              omega
            · omega
          · simp [hfor ee] at hpre
            omega
        · subst e
          rcases hg (V.forward b == head) with hy | hy
          · simp only [Bool.not_false] at hy
            have hr := h.remoteAfterTail rfl
            omega
          · omega
  · rintro ⟨hne,hbw,hpre⟩
    obtain ⟨hb,hfor,hgap⟩ := m.passive b hne hbw
    exact ⟨hb,by rwa [hfor,hgap]⟩

/-- Every chord-pull branch, including an empty retained packet, strictly
decreases the same rank as reversing and singularizing a bad arrow. -/
theorem earlier_pull {d : ℕ} (h : FirstPull W a e c) (m : PullBranch W V a e c) :
    Earlier d V W := by
  have hsub := m.pending_subset h
  by_cases hp : V.pending = W.pending
  · have hV (f : Bool) : V.prefixEnds f = V.atCut f c :=
      prefix_eq_atCut (hp ▸ h.mem_pending) (fun k hk => h.first k (hp ▸ hk)) f
    have hW (f : Bool) : W.prefixEnds f = W.atCut f c :=
      prefix_eq_atCut h.mem_pending h.first f
    apply earlier_of_prefix m.chords hp
    rw [hV true,hV false,hW true,hW false,m.atCut_eq_erase h true (Or.inl rfl)]
    cases he : e
    · have hh : a ∉ W.atCut true c := by
        simp [atCut,h.forward,h.remoteAfterTail he |> not_le_of_gt]
      have ht : a ∈ W.atCut false c := by
        simpa [atCut,h.pivot,h.forward,he] using h.atCut.le
      rw [Finset.erase_eq_of_notMem hh,m.atCut_eq_erase h false (Or.inr he)]
      exact Prod.Lex.right _ (card_erase_lt_of_mem ht)
    · have hh : a ∈ W.atCut true c := by
        simpa [atCut,h.pivot,h.forward,he] using h.atCut.le
      exact Prod.Lex.left _ _ (card_erase_lt_of_mem hh)
  · exact earlier_of_pending m.chords (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hp⟩)

end GPVGapWord
end
end KnotRemanence
