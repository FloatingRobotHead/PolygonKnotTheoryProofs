import Intrexagon.FixedReturn.ChordCollisions

/-!
# Source-ordered replacement stages with one fixed return

The windows are indexed in source order. At stage `i`, every earlier window
has already been replaced by its chord. The active chord begins at the
original left endpoint of window `i` and advances to an original source
point `d` in that window. The return is always the same closed segment AF.

This file proves exact trace identities, including the zero cut, and finite
collision sets. It does not infer embeddedness or ambient isotopy merely
from equality of traces.
-/

namespace Trefoil.FixedReturn
open Set
noncomputable section

/-- A finite family of disjoint original source windows, in source order. -/
structure OrderedWindows (a f : ℝ) (n : ℕ) where
  left : Fin n → ℝ
  right : Fin n → ℝ
  order : ∀ i, a < left i ∧ left i < right i ∧ right i < f
  separated : ∀ i j, i < j → right i ≤ left j

/-- The closed geometric chord between two original source points. -/
def chordTrace (g : ℝ → Space) (c d : ℝ) : Set Space :=
  edge (g c) (g d) '' Icc (0 : ℝ) 1

theorem compact_chordTrace (g : ℝ → Space) (c d : ℝ) :
    IsCompact (chordTrace g c d) :=
  isCompact_Icc.image (show Continuous (edge (g c) (g d)) by unfold edge; fun_prop)

@[simp] theorem chordTrace_self (g : ℝ → Space) (c : ℝ) :
    chordTrace g c c = {g c} := by
  have eq : edge (g c) (g c) = fun _ => g c := by
    funext s
    simp [edge, ← add_smul]
  simp [chordTrace, eq]

theorem left_mem_chordTrace (g : ℝ → Space) (c d : ℝ) :
    g c ∈ chordTrace g c d :=
  ⟨0, by simp, by simp [edge]⟩

theorem right_mem_chordTrace (g : ℝ → Space) (c d : ℝ) :
    g d ∈ chordTrace g c d :=
  ⟨1, by simp, by simp [edge]⟩

namespace OrderedWindows
variable {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)

/-- Original parameters retained after the first `k` full cuts. -/
def retainedParams (k : ℕ) : Set ℝ :=
  {x ∈ Icc a f | ∀ j : Fin n, j.val < k → x ∉ Ioo (W.left j) (W.right j)}

/-- The geometric chords of the first `k` completed windows. -/
def previousChords (g : ℝ → Space) (k : ℕ) : Set Space :=
  ⋃ j : Fin n, ⋃ (_ : j.val < k), chordTrace g (W.left j) (W.right j)

/-- A completed prefix together with the unchanged return AF. -/
def prefixTrace (g : ℝ → Space) (k : ℕ) : Set Space :=
  (g '' W.retainedParams k ∪ W.previousChords g k) ∪ chordTrace g a f

/-- Original parameters retained while the active endpoint is `d`. -/
def activeParams (i : Fin n) (d : ℝ) : Set ℝ :=
  W.retainedParams i.val \ Ioo (W.left i) d

/-- The actual active trace, with all earlier chords and the fixed return. -/
def stageTrace (g : ℝ → Space) (i : Fin n) (d : ℝ) : Set Space :=
  (g '' W.activeParams i d ∪ W.previousChords g i.val ∪
    chordTrace g (W.left i) d) ∪ chordTrace g a f

/-- The part of a stage independent of its active endpoint. It includes AF. -/
def fixedTrace (g : ℝ → Space) (i : Fin n) : Set Space :=
  (g '' W.retainedParams (i.val + 1) ∪ W.previousChords g i.val) ∪ chordTrace g a f

@[simp] theorem retainedParams_zero : W.retainedParams 0 = Icc a f := by
  ext x; simp [retainedParams]

@[simp] theorem previousChords_zero (g : ℝ → Space) : W.previousChords g 0 = ∅ := by
  ext x; simp [previousChords]

@[simp] theorem prefixTrace_zero (g : ℝ → Space) :
    W.prefixTrace g 0 = g '' Icc a f ∪ chordTrace g a f := by
  simp [prefixTrace]

theorem compact_retainedParams (k : ℕ) : IsCompact (W.retainedParams k) := by
  have eq : W.retainedParams k =
      Icc a f ∩ ⋂ j : Fin n, ⋂ (_ : j.val < k), (Ioo (W.left j) (W.right j))ᶜ := by
    ext x; simp [retainedParams]
  rw [eq]
  exact isCompact_Icc.inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isOpen_Ioo.isClosed_compl)

theorem compact_previousChords (g : ℝ → Space) (k : ℕ) :
    IsCompact (W.previousChords g k) :=
  isCompact_iUnion fun j => isCompact_iUnion fun _ => compact_chordTrace g (W.left j) (W.right j)

theorem compact_prefixTrace {g : ℝ → Space} (cg : Continuous g) (k : ℕ) :
    IsCompact (W.prefixTrace g k) :=
  (((W.compact_retainedParams k).image cg).union (W.compact_previousChords g k)).union
    (compact_chordTrace g a f)

theorem compact_activeParams (i : Fin n) (d : ℝ) : IsCompact (W.activeParams i d) :=
  (W.compact_retainedParams i.val).diff isOpen_Ioo

theorem compact_stageTrace {g : ℝ → Space} (cg : Continuous g) (i : Fin n) (d : ℝ) :
    IsCompact (W.stageTrace g i d) :=
  ((((W.compact_activeParams i d).image cg).union (W.compact_previousChords g i.val)).union
    (compact_chordTrace g (W.left i) d)).union (compact_chordTrace g a f)

theorem compact_fixedTrace {g : ℝ → Space} (cg : Continuous g) (i : Fin n) :
    IsCompact (W.fixedTrace g i) :=
  (((W.compact_retainedParams (i.val + 1)).image cg).union
    (W.compact_previousChords g i.val)).union (compact_chordTrace g a f)

/-- Every point of the current original window is still present before its
own stage. Earlier cuts cannot remove it. -/
theorem current_window_retained (i : Fin n) :
    Icc (W.left i) (W.right i) ⊆ W.retainedParams i.val := by
  intro x hx
  refine ⟨⟨(W.order i).1.le.trans hx.1, hx.2.trans (W.order i).2.2.le⟩, ?_⟩
  intro j hj hcut
  have gap := W.separated j i hj
  exact (not_lt_of_ge (gap.trans hx.1)) hcut.2

/-- Source ordering protects every window endpoint from every open cut. -/
theorem endpoint_retained (i : Fin n) (k : ℕ) {x : ℝ}
    (endpoint : x = W.left i ∨ x = W.right i) : x ∈ W.retainedParams k := by
  have inWindow : x ∈ Icc (W.left i) (W.right i) := by
    rcases endpoint with rfl | rfl
    · exact left_mem_Icc.mpr (W.order i).2.1.le
    · exact right_mem_Icc.mpr (W.order i).2.1.le
  refine ⟨⟨(W.order i).1.le.trans inWindow.1,
    inWindow.2.trans (W.order i).2.2.le⟩, ?_⟩
  intro j _ hj
  rcases lt_trichotomy j i with before | same | after
  · exact (not_lt_of_ge ((W.separated j i before).trans inWindow.1)) hj.2
  · subst j
    rcases endpoint with rfl | rfl
    · exact lt_irrefl _ hj.1
    · exact lt_irrefl _ hj.2
  · exact (not_lt_of_ge (inWindow.2.trans (W.separated i j after))) hj.1

theorem retainedParams_succ (i : Fin n) :
    W.retainedParams (i.val + 1) =
      W.retainedParams i.val \ Ioo (W.left i) (W.right i) := by
  ext x
  constructor
  · intro hx
    exact ⟨⟨hx.1, fun j hj => hx.2 j (by omega)⟩, hx.2 i (by omega)⟩
  · rintro ⟨hx, outside⟩
    refine ⟨hx.1, fun j hj => ?_⟩
    by_cases before : j.val < i.val
    · exact hx.2 j before
    · have eq : j = i := Fin.ext (by omega)
      simpa only [eq] using outside

theorem previousChords_succ (g : ℝ → Space) (i : Fin n) :
    W.previousChords g (i.val + 1) =
      W.previousChords g i.val ∪ chordTrace g (W.left i) (W.right i) := by
  ext y
  constructor
  · intro hy
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp hy
    by_cases before : j.val < i.val
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, before, hy⟩)
    · have eq : j = i := Fin.ext (by omega)
      exact Or.inr (eq ▸ hy)
  · rintro (hy | hy)
    · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨j, by omega, hy⟩
    · exact mem_iUnion₂.mpr ⟨i, by omega, hy⟩

@[simp] theorem activeParams_left (i : Fin n) :
    W.activeParams i (W.left i) = W.retainedParams i.val := by
  simp [activeParams]

@[simp] theorem activeParams_right (i : Fin n) :
    W.activeParams i (W.right i) = W.retainedParams (i.val + 1) :=
  (W.retainedParams_succ i).symm

/-- At zero cut the active chord is a single retained endpoint, so the
stage begins at exactly the preceding completed prefix. -/
@[simp] theorem stageTrace_left (g : ℝ → Space) (i : Fin n) :
    W.stageTrace g i (W.left i) = W.prefixTrace g i.val := by
  have kept : g (W.left i) ∈ g '' W.retainedParams i.val :=
    ⟨W.left i, W.endpoint_retained i i.val (Or.inl rfl), rfl⟩
  simp only [stageTrace, activeParams_left, chordTrace_self, prefixTrace]
  rw [union_eq_left.mpr (show {g (W.left i)} ⊆
    g '' W.retainedParams i.val ∪ W.previousChords g i.val by
      intro x hx; rcases mem_singleton_iff.mp hx with rfl; exact Or.inl kept)]

/-- At the right endpoint the stage is exactly the next completed prefix. -/
@[simp] theorem stageTrace_right (g : ℝ → Space) (i : Fin n) :
    W.stageTrace g i (W.right i) = W.prefixTrace g (i.val + 1) := by
  simp only [stageTrace, activeParams_right, prefixTrace, previousChords_succ, union_assoc]

/-- The original retained part consists of a fixed part and the uncut
suffix of the active source window. -/
theorem activeParams_decomposition (i : Fin n) {d : ℝ}
    (hd : d ∈ Icc (W.left i) (W.right i)) :
    W.activeParams i d = W.retainedParams (i.val + 1) ∪ Icc d (W.right i) := by
  rw [W.retainedParams_succ]
  ext x
  constructor
  · rintro ⟨hx, outside⟩
    by_cases full : x ∈ Ioo (W.left i) (W.right i)
    · exact Or.inr ⟨le_of_not_gt (fun xd => outside ⟨full.1, xd⟩), full.2.le⟩
    · exact Or.inl ⟨hx, full⟩
  · rintro (⟨hx, full⟩ | hx)
    · exact ⟨hx, fun small => full ⟨small.1, small.2.trans_le hd.2⟩⟩
    · exact ⟨W.current_window_retained i ⟨hd.1.trans hx.1, hx.2⟩,
        fun small => (not_lt_of_ge hx.1) small.2⟩

/-- This identity connects ordered stages to a height-graph motion theorem:
only the active chord and the original suffix vary. -/
theorem stageTrace_decomposition (g : ℝ → Space) (i : Fin n) {d : ℝ}
    (hd : d ∈ Icc (W.left i) (W.right i)) :
    W.stageTrace g i d = W.fixedTrace g i ∪
      (chordTrace g (W.left i) d ∪ g '' Icc d (W.right i)) := by
  rw [stageTrace, W.activeParams_decomposition i hd, image_union, fixedTrace]
  ext x; simp only [mem_union]; tauto

theorem return_subset_stageTrace (g : ℝ → Space) (i : Fin n) (d : ℝ) :
    chordTrace g a f ⊆ W.stageTrace g i d := fun _ h => Or.inr h

theorem previousChords_subset_stageTrace (g : ℝ → Space) (i : Fin n) (d : ℝ) :
    W.previousChords g i.val ⊆ W.stageTrace g i d := fun _ h => Or.inl (Or.inl (Or.inr h))

/-- The original early parameters left after the earlier replacements. -/
def earlyParams (i : Fin n) : Set ℝ := W.retainedParams i.val ∩ Icc a (W.left i)

/-- The retained original early path, kept distinct from the earlier chords. -/
def earlyRetained (g : ℝ → Space) (i : Fin n) : Set Space := g '' W.earlyParams i

theorem compact_earlyParams (i : Fin n) : IsCompact (W.earlyParams i) :=
  (W.compact_retainedParams i.val).inter_right isClosed_Icc

theorem compact_earlyRetained {g : ℝ → Space} (cg : Continuous g) (i : Fin n) :
    IsCompact (W.earlyRetained g i) := (W.compact_earlyParams i).image cg

theorem earlyRetained_subset_original (g : ℝ → Space) (i : Fin n) :
    W.earlyRetained g i ⊆ g '' Icc a (W.left i) := image_mono inter_subset_right

/-- After the active left endpoint, all original parameters are still
present except those removed by the active cut. Later windows are untouched. -/
theorem activeParams_early_late (i : Fin n) {d : ℝ}
    (hd : d ∈ Icc (W.left i) (W.right i)) :
    W.activeParams i d = W.earlyParams i ∪ Icc d f := by
  ext x
  constructor
  · rintro ⟨hx, outside⟩
    by_cases early : x ≤ W.left i
    · exact Or.inl ⟨hx, hx.1.1, early⟩
    · exact Or.inr ⟨le_of_not_gt (fun xd => outside ⟨lt_of_not_ge early, xd⟩), hx.1.2⟩
  · rintro (hx | hx)
    · exact ⟨hx.1, fun cut => not_lt_of_ge hx.2.2 cut.1⟩
    · have after : W.left i ≤ x := hd.1.trans hx.1
      refine ⟨⟨⟨(W.order i).1.le.trans after, hx.2⟩, ?_⟩,
        fun cut => not_lt_of_ge hx.1 cut.2⟩
      intro j hj inside
      exact not_lt_of_ge ((W.separated j i hj).trans after) inside.2

/-- The stage at any valid active endpoint has exactly the four pieces used
in the cone comparison: retained original early pieces, earlier chords,
the active chord, and the untouched original late arc, with the same AF. -/
theorem stageTrace_early_late (g : ℝ → Space) (i : Fin n) {d : ℝ}
    (hd : d ∈ Icc (W.left i) (W.right i)) :
    W.stageTrace g i d =
      (W.earlyRetained g i ∪ W.previousChords g i.val) ∪
      chordTrace g (W.left i) d ∪ g '' Icc d f ∪ chordTrace g a f := by
  rw [stageTrace, W.activeParams_early_late i hd, image_union, earlyRetained]
  ext x; simp only [mem_union]; tauto

/-- Convex private regions contain their entire inserted chords. This
transfers any separately proved cone protection of the regions to J. -/
theorem previousChords_subset_regions (g : ℝ → Space) (i : Fin n)
    (regions : Fin n → Set Space)
    (convex : ∀ j, j < i → Convex ℝ (regions j))
    (ends : ∀ j, j < i → g (W.left j) ∈ regions j ∧ g (W.right j) ∈ regions j) :
    W.previousChords g i.val ⊆ ⋃ j : Fin n, ⋃ (_ : j < i), regions j := by
  intro Y hY
  obtain ⟨j, hj, u, hu, rfl⟩ := mem_iUnion₂.mp hY
  exact mem_iUnion₂.mpr ⟨j, hj, convex j hj (ends j hj).1 (ends j hj).2
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)⟩

theorem previousChords_clear_of_regions (g : ℝ → Space) (i : Fin n)
    (regions : Fin n → Set Space)
    (convex : ∀ j, j < i → Convex ℝ (regions j))
    (ends : ∀ j, j < i → g (W.left j) ∈ regions j ∧ g (W.right j) ∈ regions j)
    {C : Set Space} (clear : ∀ j, j < i → Disjoint (regions j) C) :
    Disjoint (W.previousChords g i.val) C := by
  apply Set.disjoint_left.mpr
  intro Y hY hC
  obtain ⟨j, hj, inRegion⟩ := mem_iUnion₂.mp (W.previousChords_subset_regions g i regions convex ends hY)
  exact Set.disjoint_left.mp (clear j hj) inRegion hC

/-- The collision times of one active stage, with AF fixed. -/
def stageEvents (K : AnalyticKnot) (i : Fin n) : Set ℝ :=
  {d ∈ Icc (W.left i) (W.right i) | ChordReturnCollision K a (W.left i) f d}

theorem finite_stageEvents (K : AnalyticKnot) (i : Fin n)
    (G : AnchoredGoodCut K a f) (hit : G.normal (K.curve (W.left i)) = G.level) :
    (W.stageEvents K i).Finite :=
  finite_chord_return_collisions G hit (W.left i) (W.right i)

/-- The total set of stage-labelled collisions is finite; a source time is
not confused with the same number occurring in another stage. -/
theorem finite_labelled_events (K : AnalyticKnot)
    (planes : ∀ i : Fin n, AnchoredGoodCut K a f)
    (hits : ∀ i, (planes i).normal (K.curve (W.left i)) = (planes i).level) :
    {event : Fin n × ℝ | event.2 ∈ W.stageEvents K event.1}.Finite := by
  have finite : (⋃ i : Fin n, (fun d => (i, d)) '' W.stageEvents K i).Finite :=
    Set.finite_iUnion fun i => (W.finite_stageEvents K i (planes i) (hits i)).image _
  apply finite.subset
  rintro ⟨i, d⟩ hd
  exact mem_iUnion.mpr ⟨i, d, hd, rfl⟩

end OrderedWindows
end
end Trefoil.FixedReturn
