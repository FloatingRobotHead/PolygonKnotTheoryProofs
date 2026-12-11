import IntrexagonCorner436
import TrexagonDirectAligned

/-!
# Local crossing comparison from original-arc cone clearance

These theorems use no global contact ordering or aligned-ruling assumptions.
The remaining inputs are explicit compact-buffer clearances and the containment
of the crossing chart's smoothed components in those buffers.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle EndpointBall
open scoped Topology
open private compact_sweep sweep_union from PrivateRadialClearance
open private reversed_private_cut reverseGoodCut from ReversePrivateProtection
open private sphere_on_clear_source_cone from Trefoil.SourceReturnCrossing
noncomputable section

theorem compact_original_arc (K : AnalyticKnot) (a b : ℝ) :
    IsCompact (originalArc K a b) :=
  isCompact_Icc.image (K.analytic.contDiff (n := 1)).continuous

theorem reverse_original_arc (K : AnalyticKnot) (a b : ℝ) :
    originalArc (reverseSource K) (-b) (-a) = originalArc K a b := revArc K a b

private theorem original_reversed_cut
    {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) :
    OriginalArcCut (reverseSource K) (-b) (-r) (-l) (-a) (reverseGoodCut G) := by
  have rev := reversed_private_cut cut.privateCut
  exact ⟨rev.order,rev.hits,rev.crosses⟩

/-- Uniform original-arc contraction remains valid with compact buffers whose
initial cones are already disjoint. -/
theorem original_arcs_protected_clear_at_all_small_scales
    {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K)
    {B C : Set Space} (bC : IsCompact B) (cC : IsCompact C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (originalArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l)) C) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l ∪ B))
        (shifted ((1/2 : ℝ) • (K.curve b+K.curve r)) ε '' (originalArc K r b ∪ C)) := by
  let M := (1/2 : ℝ) • (K.curve b+K.curve r)
  obtain ⟨d, hd, clear⟩ := original_arcs_clear_at_all_small_scales cut noHexagon
  have lim := (disjoint_near_shift (compact_sweep _ bC).isClosed
    ((compact_original_arc K r b).union cC) early M).and
    (disjoint_near_shift (compact_sweep _ (compact_original_arc K a l)).isClosed cC late M)
  obtain ⟨e, ep, near⟩ := Metric.mem_nhds_iff.mp lim
  refine ⟨min d e, ⟨lt_min hd.1 ep, (min_le_left _ _).trans hd.2⟩, ?_⟩
  intro ε he
  obtain ⟨bd, ne⟩ := near (show ε ∈ ball (0 : ℝ) e by
    simpa [Real.dist_eq, abs_of_pos he.1] using he.2.trans_le (min_le_right d e))
  have core := clear ε ⟨he.1, he.2.trans_le (min_le_left d e)⟩
  rw [sweep_union]
  apply disjoint_union_left.mpr
  refine ⟨?_, bd⟩
  rw [image_union]
  exact disjoint_union_right.mpr ⟨core, ne⟩

/-- The original-arc cone's unwanted intersection misses the whole return. -/
theorem original_collision_off_return
    {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) :
    Disjoint (originalArc K a l ∩ AlignedCut.sweep (K.curve b) (originalArc K r b))
      (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) := by
  apply (DirectAligned.private_collision_off_return cut.privateCut).mono_left
  rintro x ⟨hx,s,hs,E,hE,eq⟩
  exact ⟨Or.inl hx,s,hs,E,Or.inl hE,eq⟩

/-- Contract only near the unwanted original-arc intersections, fixing both
buffers, the whole late source arc, and a neighborhood of the actual return.
This is the localized cone-clearing step used before the sphere comparison. -/
theorem OriginalArcCut.localized_cone_clearance
    {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    {late early : Set Space} (cl : IsCompact late) (ce : IsCompact early)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve b) late) (originalArc K a l ∪ early))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve b) (originalArc K r b)) early) :
    ∃ J : Space ≃ₜ Space,
      (∀ x ∈ ((originalArc K r b ∪ late) ∪ early) ∪
        (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1),
        ∀ᶠ y in 𝓝 x, J y = y) ∧
      Disjoint (AlignedCut.sweep (K.curve b) (originalArc K r b ∪ late))
        (J '' (originalArc K a l ∪ early)) := by
  let B := K.curve b
  let A := K.curve a
  let I := originalArc K r b ∪ late
  let O := originalArc K a l ∪ early
  let D := AlignedCut.sweep B I
  let line := edge A B '' Icc (0:ℝ) 1
  let M : Space := (1/2:ℝ) • (K.curve a + K.curve l)
  have ci : IsCompact I := (compact_original_arc K r b).union cl
  have co : IsCompact O := (compact_original_arc K a l).union ce
  have cd : IsCompact D := compact_sweep B ci
  have cLine : IsCompact line := isCompact_Icc.image (show Continuous (edge A B) by unfold edge; fun_prop)
  have hit : O ∩ D = originalArc K a l ∩ AlignedCut.sweep B (originalArc K r b) :=
    DirectAligned.private_intersection lateClear earlyClear
  have subset_sweep (U : Set Space) : U ⊆ AlignedCut.sweep B U := by
    intro x hx; exact ⟨1,by simp,x,hx,by simp⟩
  have away : Disjoint (O ∩ D) (I ∪ line) := by
    apply disjoint_union_right.mpr
    constructor
    · rw [hit]
      apply Set.disjoint_left.mpr
      rintro x ⟨ht,hs⟩ (hin|hedit)
      · exact Set.disjoint_left.mp cut.privateCut.disjointLoops (Or.inl ht) (Or.inl hin)
      · exact Set.disjoint_left.mp lateClear (subset_sweep late hedit) (.inl ht)
    · rw [hit]; exact original_collision_off_return cut
  have available : ∀ η>0, ∃ e∈Ioo (0:ℝ) η, Disjoint D (shifted M e '' O) := by
    have noRev : ¬HasTrefoilHexagon (reverseSource K) := fun h => noHex (trexagon_of_reversed_source h)
    intro η ep
    have lateR : Disjoint (AlignedCut.sweep ((reverseSource K).curve (-b)) late)
        (originalArc (reverseSource K) (-l) (-a) ∪ early) := by
      rw [reverse_original_arc]
      simpa only [reverseSource,neg_neg] using! lateClear
    have earlyR : Disjoint (AlignedCut.sweep ((reverseSource K).curve (-b))
        (originalArc (reverseSource K) (-b) (-r))) early := by
      rw [reverse_original_arc]
      simpa only [reverseSource,neg_neg] using! earlyClear
    obtain ⟨δ,hδ,clears⟩ := original_arcs_protected_clear_at_all_small_scales
      (original_reversed_cut cut) noRev cl ce lateR earlyR
    obtain ⟨e,positive,small⟩ := exists_between (lt_min hδ.1 ep)
    have dis := clears e ⟨positive,small.trans_le (min_le_left δ η)⟩
    rw [reverse_original_arc,reverse_original_arc] at dis
    exact ⟨e,⟨positive,small.trans_le (min_le_right δ η)⟩,
      by simpa only [D,I,O,M,B,reverseSource,neg_neg] using! dis⟩
  have allAway : Disjoint (O ∩ D) ((I ∪ early) ∪ line) := by
    apply Set.disjoint_left.mpr
    rintro x hx ((hi|he)|hl)
    · exact Set.disjoint_left.mp away hx (Or.inl hi)
    · rw [hit] at hx
      exact Set.disjoint_left.mp earlyClear hx.2 he
    · exact Set.disjoint_left.mp away hx (Or.inr hl)
  exact DirectAligned.localize_shift M co cd.isClosed ((ci.union ce).union cLine).isClosed
    allAway available

/-- A localized contraction of original source arcs yields a separating sphere
whose crossing of the actual return is unique and transverse. -/
theorem OriginalArcCut.sphere_of_buffers
    {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    {late early : Set Space} (cl : IsCompact late) (ce : IsCompact early)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve b) late) (originalArc K a l ∪ early))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve b) (originalArc K r b)) early) :
    ∃ W : Space ≃ₜ Space,
      (∀ x ∈ originalArc K r b ∪ late, ‖W x‖<1) ∧
      (∀ x ∈ originalArc K a l ∪ early, 1<‖W x‖) ∧
      TransverseChordLevel W 1 (K.curve a) (K.curve b) := by
  let B := K.curve b
  let A := K.curve a
  let I := originalArc K r b ∪ late
  let O := originalArc K a l ∪ early
  have ci : IsCompact I := (compact_original_arc K r b).union cl
  have co : IsCompact O := (compact_original_arc K a l).union ce
  obtain ⟨J,fix,clear⟩ := cut.localized_cone_clearance noHex cl ce lateClear earlyClear
  have pin (v) (hv : v∈Icc (0:ℝ) 1) := fix (edge A B v) (Or.inr (mem_image_of_mem _ hv))
  have bIn : B ∈ I := .inl ⟨b,right_mem_Icc.mpr cut.order.2.2.1.le,rfl⟩
  have aOut : A ∈ O := .inl ⟨a,left_mem_Icc.mpr cut.order.1.le,rfl⟩
  have aFix : J A = A := by simpa [edge] using (pin 0 (by simp)).self_of_nhds
  obtain ⟨W,low,high,level⟩ := sphere_on_clear_source_cone ci (co.image J.continuous) bIn
    (show A ∈ J '' O from ⟨A,aOut,aFix⟩) clear
  refine ⟨J.trans W,?_,?_,DirectAligned.preserve_level level.reverse pin⟩
  · intro x hx
    change ‖W (J x)‖<1
    rw [(fix x (.inl (.inl hx))).self_of_nhds]
    exact low x hx
  · intro x hx
    exact high (J x) (mem_image_of_mem J hx)

/-- At a single charted crossing, the original-arc buffer hypotheses suffice
to compare the actual families on the two sides of the event. -/
theorem crossing_of_original_arc_buffers
    {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    {l r : ℝ} {G : GoodCut K} (cut : OriginalArcCut K E.a l r E.b G)
    (noHex : ¬HasTrefoilHexagon K) {late early : Set Space}
    (cl : IsCompact late) (ce : IsCompact early)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve E.b) late) (originalArc K E.a l ∪ early))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve E.b) (originalArc K r E.b)) early)
    (inLate : C.componentTrace E.b true ⊆ originalArc K r E.b ∪ late)
    (inEarly : C.componentTrace E.b false ⊆ originalArc K E.a l ∪ early) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  obtain ⟨W,lo,hi,level⟩ := cut.sphere_of_buffers noHex cl ce lateClear earlyClear
  exact crossing_of_source_return_sphere C fan aff W one_pos true
    (fun x h => lo x (inLate h)) (fun x h => hi x (inEarly h)) level.unique level.regular

/-- Consequently an event with different knot types cannot have these local
original-arc and buffer clearances unless an inscribed trefoil exists. -/
theorem hexagon_of_event_original_arc_buffers
    {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    {l r : ℝ} {G : GoodCut K} (cut : OriginalArcCut K E.a l r E.b G)
    {late early : Set Space} (cl : IsCompact late) (ce : IsCompact early)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve E.b) late) (originalArc K E.a l ∪ early))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve E.b) (originalArc K r E.b)) early)
    (inLate : C.componentTrace E.b true ⊆ originalArc K r E.b ∪ late)
    (inEarly : C.componentTrace E.b false ⊆ originalArc K E.a l ∪ early) : HasTrefoilHexagon K := by
  by_contra noHex
  exact Event.no_crossing_isotopy E
    (crossing_of_original_arc_buffers C fan aff cut noHex cl ce lateClear earlyClear inLate inEarly)

end
end Trefoil.OneHole.Extraction
