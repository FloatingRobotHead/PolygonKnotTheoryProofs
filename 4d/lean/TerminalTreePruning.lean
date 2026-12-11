import MatchedTerminalIntervals
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set GPVPositionedWord
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool} (D : Drawing W s)

/-- Even the far tip of a first-visit edge is absent from the entire already
traversed projection. The near tip is the single attachment to that prefix. -/
theorem leaf_clear_prefix (ow : W.Ordered) (term : W.Terminal) (k : W.chordLabels) {u v : ℝ}
    (move : u∈Ioc (D.prev (chordVisit D k false)) (chordVisit D k false))
    (past : v∈Icc 0 (D.prev (chordVisit D k false))) :
    D.shadow.curve u ≠ D.shadow.curve v := by
  have vu : v<u := past.2.trans_lt move.1
  have endlt : chordVisit D k false<1 := (D.shadow.inPeriod _).2
  have vp : v∈Ico 0 1 := ⟨past.1,vu.trans_le (move.2.trans endlt.le)⟩
  intro eq
  rcases move.2.eq_or_lt with top|before
  · subst u
    rcases D.chord_partner false vp eq with good|bad
    · exact vu.ne good
    · exact ((vu.trans (D.chord_first_lt ow k)).ne bad)
  · exact vu.ne (D.incoming_fiber ow term k ⟨move.1,before⟩ vp eq).symm

def forest (s : Finset W.chordLabels) : Set ProjectionPlane :=
  {D.shadow.curve 0} ∪ ⋃ k∈s, D.shadow.curve '' D.incoming k

theorem forest_compact (s : Finset W.chordLabels) : IsCompact (D.forest s) :=
  isCompact_singleton.union (s.finite_toSet.isCompact_biUnion (fun _k _ => isCompact_Icc.image D.shadow.smooth.continuous))

theorem forest_insert (s : Finset W.chordLabels) (k : W.chordLabels) :
    D.forest (insert k s)=D.forest s ∪ D.shadow.curve '' D.incoming k := by
  ext x
  simp only [forest,mem_union,Set.mem_singleton_iff,mem_iUnion,Finset.mem_insert]
  aesop

theorem leaf_clear_forest (ow : W.Ordered) (term : W.Terminal) (s : Finset W.chordLabels)
    {k : W.chordLabels} (before : ∀ j∈s, chordVisit D j false < chordVisit D k false)
    {u : ℝ} (move : u∈Ioc (D.prev (chordVisit D k false)) (chordVisit D k false)) :
    D.shadow.curve u∉D.forest s := by
  rintro (root|edge)
  · exact D.leaf_clear_prefix ow term k move ⟨le_rfl,D.prev_nonneg _⟩ root
  · obtain ⟨j,x⟩ := Set.mem_iUnion.mp edge
    obtain ⟨hj,v,hv,eq⟩ := Set.mem_iUnion.mp x
    exact D.leaf_clear_prefix ow term k move ⟨(D.prev_nonneg _).trans hv.1,
      hv.2.trans (D.before_prev (before j hj))⟩ eq.symm

/-- If a partial collection contains every earlier first visit, its geometric
forest already contains the next edge's near tip, including at the seam. -/
theorem leaf_root_in_forest (ow : W.Ordered) (interior : ∀ q, 0<D.shadow.visit q)
    (s : Finset W.chordLabels) {k : W.chordLabels}
    (includeEarlier : ∀ j, chordVisit D j false<chordVisit D k false → j∈s) :
    D.shadow.curve (D.prev (chordVisit D k false))∈D.forest s := by
  rw [D.edge_start k]
  cases hp : D.parent (some k) with
  | none => exact Or.inl rfl
  | some j =>
    have lt := D.parent_time_lt ow interior hp
    exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨includeEarlier j lt,chordVisit D j false,
      ⟨(D.prev_lt (interior _)).le,le_rfl⟩,rfl⟩⟩)

theorem exit_not_chord {j : Option W.chordLabels} {u : ℝ} (hu : u∈D.exitGap j)
    (k : W.chordLabels) (b : Bool) : u ≠ chordVisit D k b := by
  rintro rfl
  exact hu.1.not_ge (D.before_prev hu.2)

private theorem based_root_fiber (interior : ∀ q, 0<D.shadow.visit q) {u : ℝ} (hu : u∈Ico 0 1)
    (eq : D.shadow.curve 0=D.shadow.curve u) : u=0 := by
  by_contra ne
  obtain ⟨k,b,h,_⟩ := D.shadow.complete 0 (by norm_num) u hu (Ne.symm ne) eq
  exact (interior (k,b)).ne h

/-- No open connector point can project onto the actual embedded tree.
This assertion covers ordinary self-crossings of the connector itself. -/
theorem exit_avoids_forest (ow : W.Ordered) (term : W.Terminal) (interior : ∀ q, 0<D.shadow.visit q)
    (s : Finset W.chordLabels) {j : Option W.chordLabels} {u : ℝ} (hu : u∈D.exitGap j) :
    D.shadow.curve u∉D.forest s := by
  have upper : D.exitTime j≤1 := by cases j; rfl; exact (D.shadow.inPeriod _).2.le
  have pos : 0<u := (D.prev_nonneg _).trans_lt hu.1
  have period : u∈Ico 0 1 := ⟨pos.le,hu.2.trans_le upper⟩
  have root : D.shadow.curve u ≠ D.shadow.curve 0 := fun eq => pos.ne' (D.based_root_fiber interior period eq.symm)
  have marked (k b) : D.shadow.curve u ≠ D.shadow.curve (chordVisit D k b) := by
    intro h
    rcases D.chord_partner b period h.symm with eq|eq <;> exact D.exit_not_chord hu k _ eq
  rintro (atRoot|edges)
  · exact root atRoot
  · obtain ⟨k,h⟩ := mem_iUnion.mp edges
    obtain ⟨_,v,hv,eq⟩ := mem_iUnion.mp h
    rcases hv.1.eq_or_lt with left|left
    · rw [←left] at eq
      rcases D.prev_cases (chordVisit D k false) with z|⟨i,b,w,_⟩
      · exact root (z ▸ eq.symm)
      · exact marked _ _ (w.symm ▸ eq.symm)
    · rcases hv.2.eq_or_lt with endEq|right
      · exact marked k false (endEq ▸ eq.symm)
      · have coinc := D.incoming_fiber ow term k ⟨left,right⟩ period eq
        exact Set.disjoint_left.mp (D.incoming_disjoint_exitGap k j) (coinc ▸ hv) hu

/-- The compact projected connector blocks can all be excluded from one
open neighborhood of the entire embedded first-visit tree. -/
theorem forest_clear_neighborhood (ow : W.Ordered) (term : W.Terminal) (interior : ∀ q, 0<D.shadow.visit q)
    (K : DescendingOutsideIntervals (Option W.chordLabels))
    (inside : ∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) :
    ∃ U : Set ProjectionPlane, IsOpen U ∧ D.forest Finset.univ ⊆ U ∧
      ∀ j u, u∈Icc (K.left j) (K.right j) → D.shadow.curve u∉U := by
  let pieces := ⋃ j, D.shadow.curve '' Icc (K.left j) (K.right j)
  have compact : IsCompact pieces := isCompact_iUnion fun _ => isCompact_Icc.image D.shadow.smooth.continuous
  refine ⟨piecesᶜ,compact.isClosed.isOpen_compl,?_,?_⟩
  · intro x hx hp
    obtain ⟨j,h⟩ := mem_iUnion.mp hp
    obtain ⟨u,hu,rfl⟩ := h
    exact D.exit_avoids_forest ow term interior _ (inside j hu) hx
  · intro j u hu h
    exact h (mem_iUnion.mpr ⟨j,u,hu,rfl⟩)

/-- Both parameter visits of every processed vertex project into the
already aligned forest; either arm can be the next attachment. -/
theorem prior_vertex_mem (interior : ∀ q, 0<D.shadow.visit q) (a : Finset W.chordLabels)
    {k : W.chordLabels} (hk : k∈a) (b : Bool) :
    D.shadow.curve (chordVisit D k b) ∈ D.forest a := by
  have same : D.shadow.curve (chordVisit D k b)=D.shadow.curve (chordVisit D k false) := by
    cases b
    · rfl
    · exact (D.shadow.pair _).symm
  rw [same]
  exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,_,⟨(D.prev_lt (interior _)).le,le_rfl⟩,rfl⟩⟩)

/-- The near tip is either the seam or a particular arm at an earlier vertex. -/
theorem next_attachment (ow : W.Ordered) (a : Finset W.chordLabels)
    (k : W.chordLabels) (prior : ∀ i, chordVisit D i false<chordVisit D k false → i∈a) :
    D.prev (chordVisit D k false)=0 ∨ ∃ j∈a, ∃ b, D.prev (chordVisit D k false)=chordVisit D j b := by
  rcases D.prev_cases (chordVisit D k false) with zero|⟨j,b,e,l⟩
  · exact Or.inl zero
  · have le : chordVisit D j false≤chordVisit D j b := by cases b; rfl; exact (D.chord_first_lt ow j).le
    exact Or.inr ⟨j,prior j (le.trans_lt (e ▸ l)),b,e.symm⟩

end
end KnotRemanence.Oriented.PullValue.Drawing
