import Intrexagon.FixedReturn.AnchoredGeometry
import IntrexagonRelativeGraph436
import IntrexagonAvailability436

/-!
# Restoring supported cuts while fixing the return

Only collinear triples containing a return endpoint are excluded.  This weak
plane condition forces a supported cut to have a strictly supported endpoint.
Consequently its entire graph interpolation avoids the fixed return.  The
existing graph-motion construction then gives an actual ambient isotopy which
fixes a uniform neighborhood of that return.

The results below take explicit graph coordinates and geometric bounds on the
retained trace.  They do not assume an isotopy of the cut, and they do not assert
that a moving physical family already supplies those bounds.
-/

namespace Trefoil.FixedReturn

open Set Filter Metric OneHole.Extraction
open scoped Topology
open private independent_three from IntrexagonRelativeGraph436

noncomputable section

/-- An anchored cutting plane and a supporting halfspace cannot contain both
cut endpoints in their boundary.  Only the triple `a,l,r` uses noncollinearity.
-/
theorem AnchoredGoodCut.strict_endpoint {K : AnalyticKnot} {a b : ℝ}
    (G : AnchoredGoodCut K a b) {l r c d level : ℝ}
    (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (distinctL : K.curve l ≠ K.curve a)
    (distinctR : K.curve r ≠ K.curve a)
    (distinctLR : K.curve r ≠ K.curve l)
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (anchor : H (K.curve a) = level)
    (side : ∀ u ∈ Ioo c d, level ≤ H (K.curve u)) :
    level < H (K.curve l) ∨ level < H (K.curve r) := by
  by_contra neg
  have atL : H (K.curve l) = level := le_antisymm
    (le_of_not_gt (fun h => neg (Or.inl h))) (side l hl)
  have atR : H (K.curve r) = level := le_antisymm
    (le_of_not_gt (fun h => neg (Or.inr h))) (side r hr)
  have localMin : IsLocalMin (fun u => H (K.curve u)) l := by
    filter_upwards [isOpen_Ioo.mem_nhds hl] with u hu
    simpa only [atL] using side u hu
  have velocity : H (deriv K.curve l) = 0 := localMin.hasDerivAt_eq_zero
    (H.hasFDerivAt.comp_hasDerivAt l (K.analytic l trivial).differentiableAt.hasDerivAt)
  let v : Fin 3 → Space := ![deriv K.curve l,K.curve l-K.curve a,K.curve r-K.curve a]
  have ind : LinearIndependent ℝ v := independent_three (G.transverse l onL)
    (by simp [onL,G.left_hit]) (by simp [onR,G.left_hit])
    (G.noThree a l r (Or.inl rfl) G.left_hit onL onR distinctL distinctR distinctLR)
  have zero (j : Fin 3) : H (v j) = 0 := by
    fin_cases j
    · exact velocity
    · simp [v,atL,anchor]
    · simp [v,atR,anchor]
  have kernel : Submodule.span ℝ (range v) ≤ LinearMap.ker H.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact zero j)
  have full : Submodule.span ℝ (range v) = ⊤ := ind.span_eq_top_of_card_eq_finrank
    (by simp)
  rw [full] at kernel
  exact nonzero (ContinuousLinearMap.ext (fun x =>
    kernel (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ Space))))

/-- An interior original source interval misses a contact-free return,
including the endpoints of the return.  No event or modified-curve data enter.
-/
theorem original_interval_misses_regular_return (K : AnalyticKnot)
    {a l r b : ℝ} (al : a < l) (rb : r < b) (short : b < a+1)
    (regular : ¬contact K a b) :
    Disjoint (K.curve '' Icc l r)
      (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨w,hw,eq⟩
  have as : a < s := al.trans_le hs.1
  have sb : s < b := hs.2.trans_lt rb
  by_cases atStart : w = 0
  · subst w
    exact curve_distinct_short K as (by linarith) (by simpa [edge] using eq.symm)
  by_cases atEnd : w = 1
  · subst w
    exact curve_distinct_short K sb (by linarith) (by simpa [edge] using eq)
  exact regular ⟨s,⟨as,sb⟩,w,⟨lt_of_le_of_ne hw.1 (Ne.symm atStart),
    lt_of_le_of_ne hw.2 atEnd⟩,eq.symm⟩

private theorem anchored_halfspace_data {K : AnalyticKnot} {a b l r c d : ℝ}
    (G : AnchoredGoodCut K a b)
    (al : a < l) (lr : l < r) (rb : r < b) (short : b < a+1)
    (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve b) = H (K.curve a))
    (side : ∀ s ∈ Ioo c d, H (K.curve a) ≤ H (K.curve s)) :
    (∀ s ∈ Icc l r, H (K.curve a) ≤ H (K.curve s)) ∧
    (H (K.curve a) < H (K.curve l) ∨ H (K.curve a) < H (K.curve r)) ∧
    ∀ x ∈ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1,
      H x = H (K.curve a) := by
  refine ⟨?_,?_,?_⟩
  · intro s hs
    exact side s ⟨hl.1.trans_le hs.1,hs.2.trans_lt hr.2⟩
  · exact G.strict_endpoint hl hr onL onR
      (curve_distinct_short K al (by linarith))
      (curve_distinct_short K (al.trans lr) (by linarith))
      (curve_distinct_short K lr (by linarith)) H nonzero rfl side
  · rintro _ ⟨u,_,rfl⟩
    simp only [edge,map_add,map_smul,smul_eq_mul,returnPlane]
    ring

/-- The original arc-to-chord interpolation avoids the complete fixed return
when the original interval is supported and the cut plane is anchored-good.
-/
theorem halfspace_cut_graph_track_clear {K : AnalyticKnot} {a b l r c d : ℝ}
    (G : AnchoredGoodCut K a b)
    (al : a < l) (lr : l < r) (rb : r < b) (short : b < a+1)
    (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc l r))
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve b) = H (K.curve a))
    (side : ∀ s ∈ Ioo c d, H (K.curve a) ≤ H (K.curve s))
    (regular : ¬contact K a b) :
    Disjoint (Cap.graphChordTrack K.curve p l r)
      (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) := by
  obtain ⟨side',strict,inPlane⟩ :=
    anchored_halfspace_data G al lr rb short hl hr onL onR H nonzero returnPlane side
  exact Intrexagon.RelativeGraph.graphChordTrack_disjoint_of_halfspace
    K.curve lr p mono H side' strict inPlane
    (original_interval_misses_regular_return K al rb short regular)

/-- A single ambient motion carries the original cut arc to its chord and
fixes a uniform neighborhood of `AF`.  Any nearby return contained in that
neighborhood is fixed by this very same motion.
-/
theorem restore_halfspace_cut {K : AnalyticKnot} {a b l r c d : ℝ}
    (G : AnchoredGoodCut K a b)
    (al : a < l) (lr : l < r) (rb : r < b) (short : b < a+1)
    (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc l r))
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve b) = H (K.curve a))
    (side : ∀ s ∈ Ioo c d, H (K.curve a) ≤ H (K.curve s))
    (regular : ¬contact K a b)
    (o : Space) (ρ : ℝ) (pos : 0 < ρ)
    (near : ∀ s ∈ Icc l r, K.curve s ∈ closedBall o (ρ/4)) :
    ∃ δ > 0, ∃ J : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => J z.1 z.2) ∧
      Continuous (fun z : Time × Space => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧
      (∀ t x, (2*ρ ≤ dist x o ∨ p x ≤ p (K.curve l) ∨ p (K.curve r) ≤ p x) ∨
        x ∈ cthickening δ (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) →
        J t x = x) ∧
      J 1 '' (K.curve '' Icc l r) = edge (K.curve l) (K.curve r) '' Icc 0 1 := by
  obtain ⟨side',strict,inPlane⟩ :=
    anchored_halfspace_data G al lr rb short hl hr onL onR H nonzero returnPlane side
  have cf : Continuous K.curve := K.analytic.continuous
  have closed : IsClosed (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  exact Intrexagon.RelativeGraph.restore_halfspace_cut K.curve cf lr p mono H
    side' strict closed inPlane (original_interval_misses_regular_return K al rb short regular)
    o ρ pos near

/-- Restoring a supported chord to its original arc preserves the actual
returned trace by an ambient isotopy fixing both the retained trace and `AF`.
The retained trace is required only to lie in the explicitly fixed region.
-/
theorem restore_halfspace_cut_relative {K : AnalyticKnot} {a b l r c d : ℝ}
    (G : AnchoredGoodCut K a b)
    (al : a < l) (lr : l < r) (rb : r < b) (short : b < a+1)
    (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc l r))
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve b) = H (K.curve a))
    (side : ∀ s ∈ Ioo c d, H (K.curve a) ≤ H (K.curve s))
    (regular : ¬contact K a b)
    (o : Space) (ρ : ℝ) (pos : 0 < ρ)
    (near : ∀ s ∈ Icc l r, K.curve s ∈ closedBall o (ρ/4)) :
    ∃ δ > 0, ∀ S : Set Space,
      (∀ x ∈ S, (2*ρ ≤ dist x o ∨ p x ≤ p (K.curve l) ∨ p (K.curve r) ≤ p x) ∨
        x ∈ cthickening δ (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1)) →
      AmbientIsotopicFixing (S ∪ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1)
        ((S ∪ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) ∪
          edge (K.curve l) (K.curve r) '' Icc 0 1)
        ((S ∪ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) ∪
          K.curve '' Icc l r) := by
  obtain ⟨side',strict,inPlane⟩ :=
    anchored_halfspace_data G al lr rb short hl hr onL onR H nonzero returnPlane side
  have cf : Continuous K.curve := K.analytic.continuous
  have closed : IsClosed (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  obtain ⟨δ,posδ,restore⟩ := Intrexagon.RelativeGraph.restore_halfspace_cut_relative
    K.curve cf lr p mono H side' strict closed inPlane
    (original_interval_misses_regular_return K al rb short regular) o ρ pos near
  refine ⟨δ,posδ,?_⟩
  intro S safe
  have safe' (x : Space)
      (hx : x ∈ S ∪ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) :
      (2*ρ ≤ dist x o ∨ p x ≤ p (K.curve l) ∨ p (K.curve r) ≤ p x) ∨
        x ∈ cthickening δ (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) := by
    rcases hx with hx | hx
    · exact safe x hx
    · exact Or.inr (self_subset_cthickening _ hx)
  simpa only [union_assoc,union_self] using restore _ safe'

/-- An unavailable projected original-arc hull supplies the supporting
halfspace, so an anchored-good cut has a return-free interpolation track.
-/
theorem unavailable_interval_graph_track_clear
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    (depth : Space →L[ℝ] ℝ) (P : Space →L[ℝ] V)
    (chart : Function.Surjective (fun x => (depth x,P x)))
    {a b l r c d : ℝ} (G : AnchoredGoodCut K a b)
    (al : a < l) (lr : l < r) (rb : r < b) (short : b < a+1)
    (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc l r))
    (positiveReturn : 0 < depth (K.curve b-K.curve a))
    (positive : ∀ s ∈ Icc c d, 0 < depth (K.curve s-K.curve a))
    (outside : (depth (K.curve b-K.curve a))⁻¹ • P (K.curve b-K.curve a) ∉
      interior (convexHull ℝ
        ((fun s => (depth (K.curve s-K.curve a))⁻¹ • P (K.curve s-K.curve a)) '' Icc c d)))
    (regular : ¬contact K a b) :
    Disjoint (Cap.graphChordTrack K.curve p l r)
      (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) := by
  have full := Intrexagon.Availability.projected_knot_hull_interior_nonempty
    K nonplanar depth P chart (hl.1.trans hl.2) positive
  obtain ⟨H,nonzero,returnPlane,side⟩ :=
    Intrexagon.Availability.supporting_plane_of_not_mem_projected_hull
      depth P chart (A := K.curve a) (D := K.curve b) (S := K.curve '' Icc c d)
      positiveReturn (by rintro _ ⟨s,hs,rfl⟩; exact positive s hs)
      (by simpa only [image_image,Function.comp_def] using full)
      (by simpa only [image_image,Function.comp_def] using outside)
  exact halfspace_cut_graph_track_clear G al lr rb short hl hr onL onR p mono
    H nonzero returnPlane (fun s hs => side _ ⟨s,Ioo_subset_Icc_self hs,rfl⟩) regular

/-- A chord in an unavailable original interval can be restored relative to
the complete fixed return and every retained trace in the fixed region.
-/
theorem restore_unavailable_cut_relative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    (depth : Space →L[ℝ] ℝ) (P : Space →L[ℝ] V)
    (chart : Function.Surjective (fun x => (depth x,P x)))
    {a b l r c d : ℝ} (G : AnchoredGoodCut K a b)
    (al : a < l) (lr : l < r) (rb : r < b) (short : b < a+1)
    (hl : l ∈ Ioo c d) (hr : r ∈ Ioo c d)
    (onL : G.normal (K.curve l) = G.level)
    (onR : G.normal (K.curve r) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc l r))
    (positiveReturn : 0 < depth (K.curve b-K.curve a))
    (positive : ∀ s ∈ Icc c d, 0 < depth (K.curve s-K.curve a))
    (outside : (depth (K.curve b-K.curve a))⁻¹ • P (K.curve b-K.curve a) ∉
      interior (convexHull ℝ
        ((fun s => (depth (K.curve s-K.curve a))⁻¹ • P (K.curve s-K.curve a)) '' Icc c d)))
    (regular : ¬contact K a b)
    (o : Space) (ρ : ℝ) (pos : 0 < ρ)
    (near : ∀ s ∈ Icc l r, K.curve s ∈ closedBall o (ρ/4)) :
    ∃ δ > 0, ∀ S : Set Space,
      (∀ x ∈ S, (2*ρ ≤ dist x o ∨ p x ≤ p (K.curve l) ∨ p (K.curve r) ≤ p x) ∨
        x ∈ cthickening δ (edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1)) →
      AmbientIsotopicFixing (S ∪ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1)
        ((S ∪ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) ∪
          edge (K.curve l) (K.curve r) '' Icc 0 1)
        ((S ∪ edge (K.curve a) (K.curve b) '' Icc (0 : ℝ) 1) ∪
          K.curve '' Icc l r) := by
  have full := Intrexagon.Availability.projected_knot_hull_interior_nonempty
    K nonplanar depth P chart (hl.1.trans hl.2) positive
  obtain ⟨H,nonzero,returnPlane,side⟩ :=
    Intrexagon.Availability.supporting_plane_of_not_mem_projected_hull
      depth P chart (A := K.curve a) (D := K.curve b) (S := K.curve '' Icc c d)
      positiveReturn (by rintro _ ⟨s,hs,rfl⟩; exact positive s hs)
      (by simpa only [image_image,Function.comp_def] using full)
      (by simpa only [image_image,Function.comp_def] using outside)
  exact restore_halfspace_cut_relative G al lr rb short hl hr onL onR p mono
    H nonzero returnPlane (fun s hs => side _ ⟨s,Ioo_subset_Icc_self hs,rfl⟩)
    regular o ρ pos near

end

end Trefoil.FixedReturn
