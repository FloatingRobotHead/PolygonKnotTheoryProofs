import Intrexagon.FixedReturn.OrderedChords
import Trefoil.CutMovie
import Mathlib.Data.Finset.Sort

/-!
# The actual source-ordered windows of a resolved sweep

The finite physical sites are enumerated in increasing original source
order. Their closed source windows are strictly separated: an overlap
would put the same original curve point in two disjoint private rooms.
The resulting ordered replacement family uses the unchanged cuts and a
single fixed return. Its initial and final traces are exactly the original
shortcut and the existing fully edited shortcut.
-/

namespace Trefoil
open Set FixedReturn
noncomputable section

namespace ResolvedSweep
variable {K : AnalyticKnot} {a L R : ℝ} (D : Trefoil.ResolvedSweep K a L R)

/-- The increasing enumeration of the actual sites, with no new sites. -/
def orderedSite : Fin D.sites.card ↪o ℝ := D.sites.orderEmbOfFin rfl

@[simp] theorem orderedSite_mem (i : Fin D.sites.card) :
    D.orderedSite i ∈ D.sites := D.sites.orderEmbOfFin_mem rfl i

theorem orderedSite_range : range D.orderedSite = (D.sites : Set ℝ) :=
  D.sites.range_orderEmbOfFin rfl

theorem orderedSite_strictMono : StrictMono D.orderedSite :=
  D.orderedSite.strictMono

/-- Any site-indexed preparation property is preserved by enumeration. -/
theorem forall_orderedSite_iff {P : ℝ → Prop} :
    (∀ i : Fin D.sites.card, P (D.orderedSite i)) ↔ ∀ s ∈ D.sites, P s := by
  constructor
  · intro all s hs
    have hr : s ∈ range D.orderedSite := D.orderedSite_range.symm ▸ hs
    obtain ⟨i,rfl⟩ := hr
    exact all i
  · intro all i
    exact all _ (D.orderedSite_mem i)

/-- Closed source windows inherit disjointness from their private rooms. -/
theorem cut_intervals_pairwise_disjoint :
    (D.sites : Set ℝ).PairwiseDisjoint
      (fun s => Icc (D.cut s).1 (D.cut s).2) := by
  intro s hs t ht ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp (D.apart hs ht ne)
    (D.localArc s hs ⟨x,hx,rfl⟩) (D.localArc t ht ⟨x,hy,rfl⟩)

/-- Source-ordered sites force strictly separated closed cut intervals. -/
theorem cuts_strictly_ordered {s t : ℝ} (hs : s ∈ D.sites) (ht : t ∈ D.sites)
    (st : s < t) : (D.cut s).2 < (D.cut t).1 := by
  by_contra gap
  have overlap : (D.cut t).1 ≤ (D.cut s).2 := le_of_not_gt gap
  have so := D.order s hs
  have other := D.order t ht
  have inS : max (D.cut s).1 (D.cut t).1 ∈ Icc (D.cut s).1 (D.cut s).2 :=
    ⟨le_max_left _ _,max_le (so.2.1.trans so.2.2.1).le overlap⟩
  have inT : max (D.cut s).1 (D.cut t).1 ∈ Icc (D.cut t).1 (D.cut t).2 :=
    ⟨le_max_right _ _,max_le (so.2.1.trans (st.trans other.2.2.1)).le
      (other.2.1.trans other.2.2.1).le⟩
  exact Set.disjoint_left.mp (D.cut_intervals_pairwise_disjoint hs ht st.ne) inS inT

/-- The unchanged cuts, put in original source order, at one fixed return. -/
def orderedWindows (f : ℝ) (Lf : L < f) : OrderedWindows a f D.sites.card where
  left i := (D.cut (D.orderedSite i)).1
  right i := (D.cut (D.orderedSite i)).2
  order i := by
    have h := D.order _ (D.orderedSite_mem i)
    exact ⟨h.1,h.2.1.trans h.2.2.1,h.2.2.2.trans Lf⟩
  separated i j ij :=
    (D.cuts_strictly_ordered (D.orderedSite_mem i) (D.orderedSite_mem j)
      (D.orderedSite_strictMono ij)).le

@[simp] theorem orderedWindows_left (f : ℝ) (Lf : L < f) (i : Fin D.sites.card) :
    (D.orderedWindows f Lf).left i = (D.cut (D.orderedSite i)).1 := rfl

@[simp] theorem orderedWindows_right (f : ℝ) (Lf : L < f) (i : Fin D.sites.card) :
    (D.orderedWindows f Lf).right i = (D.cut (D.orderedSite i)).2 := rfl

theorem orderedWindows_site_inside (f : ℝ) (Lf : L < f) (i : Fin D.sites.card) :
    D.orderedSite i ∈ Ioo ((D.orderedWindows f Lf).left i)
      ((D.orderedWindows f Lf).right i) := by
  have h := D.order _ (D.orderedSite_mem i)
  exact ⟨h.2.1,h.2.2.1⟩

theorem orderedWindows_strict_separation (f : ℝ) (Lf : L < f)
    {i j : Fin D.sites.card} (ij : i < j) :
    (D.orderedWindows f Lf).right i < (D.orderedWindows f Lf).left j :=
  D.cuts_strictly_ordered (D.orderedSite_mem i) (D.orderedSite_mem j)
    (D.orderedSite_strictMono ij)

theorem orderedWindows_localArc (f : ℝ) (Lf : L < f) (i : Fin D.sites.card) :
    K.curve '' Icc ((D.orderedWindows f Lf).left i)
      ((D.orderedWindows f Lf).right i) ⊆ D.room (D.orderedSite i) :=
  D.localArc _ (D.orderedSite_mem i)

theorem orderedWindows_localChord (f : ℝ) (Lf : L < f) (i : Fin D.sites.card) :
    chordTrace K.curve ((D.orderedWindows f Lf).left i)
      ((D.orderedWindows f Lf).right i) ⊆ D.room (D.orderedSite i) :=
  D.localEdge _ (D.orderedSite_mem i)

/-- The fully retained original parameter set is the existing one. -/
theorem orderedWindows_retainedParams_all (f : ℝ) (Lf : L < f) :
    (D.orderedWindows f Lf).retainedParams D.sites.card = D.retainedParams f := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro s hs
    have hr : s ∈ range D.orderedSite := D.orderedSite_range.symm ▸ hs
    obtain ⟨i,rfl⟩ := hr
    exact hx.2 i i.isLt
  · intro hx
    exact ⟨hx.1,fun i _ => hx.2 _ (D.orderedSite_mem i)⟩

/-- The union of all inserted chords is unchanged by source ordering. -/
theorem orderedWindows_previousChords_all (f : ℝ) (Lf : L < f) :
    (D.orderedWindows f Lf).previousChords K.curve D.sites.card = D.segments := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨D.orderedSite i,D.orderedSite_mem i,hi⟩
  · intro hx
    obtain ⟨s,hs,hit⟩ := mem_iUnion₂.mp hx
    have hr : s ∈ range D.orderedSite := D.orderedSite_range.symm ▸ hs
    obtain ⟨i,rfl⟩ := hr
    exact mem_iUnion₂.mpr ⟨i,i.isLt,hit⟩

private theorem fixed_return_chord (f : ℝ) :
    chordTrace K.curve a f = returnEdge K a f := by
  ext x
  constructor <;> rintro ⟨u,hu,rfl⟩ <;>
    refine ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩ <;>
    dsimp [edge] <;> module

/-- The ordered family starts at exactly the original shortcut. -/
theorem orderedWindows_prefix_zero (f : ℝ) (Lf : L < f) :
    (D.orderedWindows f Lf).prefixTrace K.curve 0 = shortcut K a f := by
  rw [OrderedWindows.prefixTrace_zero]
  change K.curve '' Icc a f ∪ chordTrace K.curve a f =
    K.curve '' Icc a f ∪ returnEdge K a f
  rw [fixed_return_chord]

/-- The ordered family ends at exactly the existing fully edited shortcut. -/
theorem orderedWindows_prefix_all (f : ℝ) (Lf : L < f) :
    (D.orderedWindows f Lf).prefixTrace K.curve D.sites.card = D.family f := by
  rw [OrderedWindows.prefixTrace,D.orderedWindows_retainedParams_all,
    D.orderedWindows_previousChords_all,fixed_return_chord]
  change (K.curve '' D.retainedParams f ∪ D.segments) ∪ returnEdge K a f =
    (K.curve '' D.retainedParams f ∪ returnEdge K a f) ∪ D.segments
  ext x
  simp only [mem_union]
  tauto

/-- A non-event fixed return misses the interior of every finished chord. -/
theorem orderedWindows_finished_collision_free (f : ℝ) (Lf : L < f) (fR : f ≤ R)
    (regular : f ∉ D.events) (i : Fin D.sites.card) :
    ¬ChordReturnCollision K a ((D.orderedWindows f Lf).left i) f
      ((D.orderedWindows f Lf).right i) := by
  intro hit
  exact regular (mem_iUnion₂.mpr
    ⟨D.orderedSite i,D.orderedSite_mem i,⟨Lf.le,fR⟩,hit⟩)

/-- With the existing one-turn hypotheses, even closed finished chords
are disjoint from the whole closed fixed return. -/
theorem orderedWindows_finished_chords_clear (ha : a ∈ Ico (0 : ℝ) 1) (Ra : R < a+1)
    (f : ℝ) (Lf : L < f) (fR : f ≤ R) (regular : f ∉ D.events) :
    Disjoint ((D.orderedWindows f Lf).previousChords K.curve D.sites.card)
      (chordTrace K.curve a f) := by
  rw [D.orderedWindows_previousChords_all]
  apply Set.disjoint_left.mpr
  rintro _ inSegments ⟨u,hu,rfl⟩
  obtain ⟨s,hs,v,hv,hw,eq⟩ := D.segment_intersection ha Ra ⟨Lf.le,fR⟩ hu inSegments
  exact regular (mem_iUnion₂.mpr ⟨s,hs,⟨Lf.le,fR⟩,v,hv,u,hw,eq⟩)

end ResolvedSweep
end
end Trefoil
