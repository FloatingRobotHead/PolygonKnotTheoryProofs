import TerminalVisitIntervals
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set GPVPositionedWord
noncomputable section

variable {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg)

private theorem previous_chord (k : W.chordLabels)
    (h : D.prev (chordVisit D k false)≠0) : ∃ j, ∃ b, chordVisit D j b=D.prev (chordVisit D k false) := by
  rcases D.prev_cases (chordVisit D k false) with t|⟨j,b,q,_⟩
  · contradiction
  · exact ⟨j,b,q⟩

/-- The seam is the root. A first-visit edge attaches to the previous
chord's vertex, even when that vertex was visited on its second branch. -/
def parent (k : Option W.chordLabels) : Option W.chordLabels :=
  match k with
  | none => none
  | some j => if h : D.prev (chordVisit D j false)=0 then none
    else some (D.previous_chord j h).choose

theorem parent_none_iff (k : W.chordLabels) :
    D.parent (some k)=none ↔ D.prev (chordVisit D k false)=0 := by
  unfold parent
  split <;> simp_all

theorem parent_some {k j : W.chordLabels} (h : D.parent (some k)=some j) :
    ∃ b, chordVisit D j b=D.prev (chordVisit D k false) := by
  change (if ne : D.prev (chordVisit D k false)=0 then none else some (D.previous_chord k ne).choose) = some j at h
  split at h
  · contradiction
  · rename_i ne
    obtain rfl := Option.some.inj h
    exact (D.previous_chord k ne).choose_spec

theorem parent_time_lt (ow : W.Ordered) (interior : ∀ q, 0<D.shadow.visit q)
    {k j : W.chordLabels} (h : D.parent (some k)=some j) :
    chordVisit D j false<chordVisit D k false := by
  obtain ⟨b,q⟩ := D.parent_some h
  have le : chordVisit D j false≤chordVisit D j b := by cases b; rfl; exact (D.chord_first_lt ow j).le
  exact le.trans_lt (q ▸ D.prev_lt (interior _))

def earlierCount (k : W.chordLabels) := (D.chordTimes.filter (·<chordVisit D k false)).card

theorem count_strict {j k : W.chordLabels} (lt : chordVisit D j false<chordVisit D k false) :
    D.earlierCount j<D.earlierCount k := by
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro t ht
    have q := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨q.1,q.2.trans lt⟩
  · intro eq
    have mem : chordVisit D j false∈D.chordTimes.filter (·<chordVisit D k false) :=
      Finset.mem_filter.mpr ⟨D.mem_chordTimes.mpr ⟨j,false,rfl⟩,lt⟩
    rw [←eq] at mem
    exact (lt_irrefl _) (Finset.mem_filter.mp mem).2

/-- Following the actual edges reaches the root after at most one plus the
number of earlier chord visits. -/
theorem parent_reaches_seam (ow : W.Ordered) (interior : ∀ q, 0<D.shadow.visit q) (k : W.chordLabels) :
    ∃ r≤D.earlierCount k+1, D.parent^[r] (some k)=none := by
  induction k using (measure D.earlierCount).wf.induction with
  | h k ih =>
    cases peq : D.parent (some k) with
    | none => exact ⟨1,by omega,by simpa using peq⟩
    | some j =>
      have lt := D.count_strict (D.parent_time_lt ow interior peq)
      obtain ⟨r,hr,go⟩ := ih j lt
      exact ⟨r+1,by omega,by rw [Function.iterate_succ_apply,peq,go]⟩

def vertex : Option W.chordLabels → ProjectionPlane
  | none => D.shadow.curve 0
  | some k => D.shadow.curve (chordVisit D k false)

theorem edge_start (k : W.chordLabels) :
    D.shadow.curve (D.prev (chordVisit D k false))=D.vertex (D.parent (some k)) := by
  cases hp : D.parent (some k) with
  | none => rw [(D.parent_none_iff k).mp hp]; rfl
  | some j =>
    obtain ⟨b,eq⟩ := D.parent_some hp
    rw [←eq]
    cases b
    · rfl
    · exact (D.shadow.pair _).symm

theorem vertex_injective (interior : ∀ q, 0<D.shadow.visit q) : Function.Injective D.vertex := by
  have ne (k : W.chordLabels) : D.vertex (some k)≠D.vertex none := by
    intro eq
    rcases D.chord_partner false (show (0:ℝ)∈Ico 0 1 by norm_num) eq with eq|eq
    · exact (interior _).ne eq
    · exact (interior _).ne eq
  rintro (_|a) (_|b) eq
  · rfl
  · exact (ne b eq.symm).elim
  · exact (ne a eq).elim
  · rcases D.chord_partner false (D.shadow.inPeriod _) eq with eq|eq
    all_goals
      have h := D.shadow.distinct eq
      apply congrArg some
      apply Subtype.ext
      exact (congrArg Subtype.val (D.labels.injective (congrArg Prod.fst h))).symm

end
end KnotRemanence.Oriented.PullValue.Drawing
