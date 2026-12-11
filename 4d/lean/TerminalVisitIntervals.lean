import BareChordVisits
namespace KnotRemanence.Oriented.PullValue
open Set GPVPositionedWord
noncomputable section

variable {W : GPVPositionedWord} {sg : ℕ → Bool}
namespace Drawing
variable (D : Drawing W sg)

def chordTimes : Finset ℝ := Finset.univ.image (fun q : W.chordLabels × Bool => chordVisit D q.1 q.2)

theorem mem_chordTimes {t : ℝ} : t∈D.chordTimes ↔ ∃ k b, chordVisit D k b=t := by
  simp [chordTimes]

def prevTimes (t : ℝ) := insert 0 (D.chordTimes.filter (·<t))

def prev (t : ℝ) := (D.prevTimes t).max' (Finset.insert_nonempty ..)

theorem prev_cases (t : ℝ) :
    D.prev t=0 ∨ ∃ k b, chordVisit D k b=D.prev t ∧ D.prev t<t := by
  have h := Finset.max'_mem (D.prevTimes t) (Finset.insert_nonempty ..)
  rcases Finset.mem_insert.mp h with eq|h
  · exact Or.inl eq
  · rcases Finset.mem_filter.mp h with ⟨hc,lt⟩
    obtain ⟨k,b,eq⟩ := D.mem_chordTimes.mp hc
    exact Or.inr ⟨k,b,eq,lt⟩

theorem prev_nonneg (t : ℝ) : 0≤D.prev t := Finset.le_max' _ _ (Finset.mem_insert_self ..)

theorem prev_lt {t : ℝ} (ht : 0<t) : D.prev t<t := by
  rcases D.prev_cases t with eq|⟨_,_,_,h⟩
  · rwa [eq]
  · exact h

theorem before_prev {t : ℝ} {k : W.chordLabels} {b : Bool} (lt : chordVisit D k b<t) :
    chordVisit D k b ≤ D.prev t :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨D.mem_chordTimes.mpr ⟨k,b,rfl⟩,lt⟩))

def incoming (k : W.chordLabels) := Icc (D.prev (chordVisit D k false)) (chordVisit D k false)

theorem chord_first_lt (ow : W.Ordered) (k : W.chordLabels) :
    chordVisit D k false<chordVisit D k true :=
  (D.shows.order _ _ false true).mp (ow.2.2 k.val (Or.inr k.property))

/-- An ordinary visit before a first singular visit has a strictly intervening
singular visit. This is expressed directly on the periodic drawing. -/
theorem preceding_chord (ow : W.Ordered) (term : W.Terminal) (i : W.ActiveLabel)
    (arr : i.val∈W.arrows) (v : Bool) (k : W.chordLabels)
    (lt : D.shadow.visit (D.labels i,v)<chordVisit D k false) :
    ∃ q b, D.shadow.visit (D.labels i,v)<chordVisit D q b ∧ chordVisit D q b<chordVisit D k false := by
  let K : W.ActiveLabel := ⟨k.val,Finset.mem_union_right _ k.property⟩
  have input := (D.shows.order i K v false).mpr lt
  have des := (W.mixed_descending_iff_terminal ow sg).mpr term
  obtain ⟨q,hq,b,le,ri⟩ := des.2 i ((W.mixed_mem_arrows sg i).mpr arr) v K
    ((W.mixed_mem_chords ow sg K).mpr k.property) (by simpa [mixed] using input)
  let Q : W.chordLabels := ⟨q.val,(W.mixed_mem_chords ow sg q).mp hq⟩
  exact ⟨Q,b,(D.shows.order i q v b).mp (by simpa [mixed] using le),
    (D.shows.order q K b false).mp (by simpa [mixed] using ri)⟩

/-- The open incoming edge of each chord meets no listed crossing, ordinary or singular. -/
theorem incoming_clear (ow : W.Ordered) (term : W.Terminal) (k : W.chordLabels)
    (q : Fin D.count × Bool) :
    D.shadow.visit q ∉ Ioo (D.prev (chordVisit D k false)) (chordVisit D k false) := by
  intro between
  let i := D.labels.symm q.1
  have iq : D.labels i=q.1 := D.labels.apply_symm_apply _
  by_cases arr : i.val∈W.arrows
  · obtain ⟨u,b,l,r⟩ := D.preceding_chord ow term i arr q.2 k (by simpa only [iq] using between.2)
    rw [iq] at l
    exact (between.1.trans l).not_ge (D.before_prev r)
  · let u : W.chordLabels := ⟨i.val,(Finset.mem_union.mp i.property).resolve_left arr⟩
    have matchTime : chordVisit D u q.2 = D.shadow.visit q := congrArg (fun z => D.shadow.visit (z,q.2)) iq
    exact between.1.not_ge (matchTime ▸ D.before_prev (matchTime.symm ▸ between.2))

/-- The whole open edge has a singleton projection fiber throughout the based
period. In particular other core edges and connector arcs miss its interior. -/
theorem incoming_fiber (ow : W.Ordered) (term : W.Terminal) (k : W.chordLabels)
    {s t : ℝ} (hs : s∈Ioo (D.prev (chordVisit D k false)) (chordVisit D k false))
    (ht : t∈Ico 0 1) (eq : D.shadow.curve s=D.shadow.curve t) : s=t := by
  by_contra ne
  have ps : s∈Ico 0 1 := ⟨(D.prev_nonneg _).trans hs.1.le,hs.2.trans (D.shadow.inPeriod _).2⟩
  obtain ⟨j,b,h,_⟩ := D.shadow.complete s ps t ht ne eq
  exact D.incoming_clear ow term k (j,b) (h ▸ hs)

theorem chord_partner {k : W.chordLabels} (b : Bool) {t : ℝ} (ht : t∈Ico 0 1)
    (eq : D.shadow.curve (chordVisit D k b) = D.shadow.curve t) :
    t=chordVisit D k b ∨ t=chordVisit D k (!b) := by
  by_cases ne : chordVisit D k b = t
  · exact Or.inl ne.symm
  obtain ⟨j,v,l,r⟩ := D.shadow.complete _ (D.shadow.inPeriod _) _ ht ne eq
  have same := D.shadow.distinct l
  exact Or.inr (r.trans (congrArg (fun z : Fin D.count × Bool => D.shadow.visit (z.1,!z.2)) same.symm))

/-- The closed first-visit edge embeds, including both ends. Its far endpoint
cannot coincide with its predecessor because its partner visit occurs later. -/
theorem incoming_embeds (ow : W.Ordered) (term : W.Terminal) (k : W.chordLabels) :
    InjOn D.shadow.curve (D.incoming k) := by
  let u := chordVisit D k false
  have frame {t : ℝ} (ht : t∈D.incoming k) : t∈Ico 0 1 :=
    ⟨(D.prev_nonneg _).trans ht.1,ht.2.trans_lt (D.shadow.inPeriod _).2⟩
  have atTop {t : ℝ} (h : t∈D.incoming k) (eq : D.shadow.curve u=D.shadow.curve t) : t=u := by
    rcases D.chord_partner false (frame h) eq with good|bad
    · exact good
    · exact False.elim ((h.2.trans_lt (D.chord_first_lt ow k)).ne bad)
  intro s hs t ht eq
  rcases lt_trichotomy s t with lt|same|gt
  · by_cases top : t=u
    · exact (atTop hs (top ▸ eq.symm)).trans top.symm
    · exact (D.incoming_fiber ow term k ⟨hs.1.trans_lt lt,lt_of_le_of_ne ht.2 top⟩ (frame hs) eq.symm).symm
  · exact same
  · by_cases top : s=u
    · exact top.trans (atTop ht (top ▸ eq)).symm
    · exact D.incoming_fiber ow term k ⟨ht.1.trans_lt gt,lt_of_le_of_ne hs.2 top⟩ (frame ht) eq

end Drawing
end
end KnotRemanence.Oriented.PullValue
