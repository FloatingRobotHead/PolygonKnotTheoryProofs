import TrexagonCompat
import TrexagonDirectAlignedIncidence
import TrexagonDirectAlignedLevel
import TrexagonDirectAlignedMotion
import PrivateRadialClearance
import IntrexagonUniformCone436
import ReversePrivateProtection
import SplitBandCoreClearance
import Trefoil.SourceReturnCrossing

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle EndpointBall
open scoped Topology NNReal
open private compact_sweep sweep_union from PrivateRadialClearance
open private reversed_private_cut from ReversePrivateProtection
open private sphere_on_clear_source_cone from Trefoil.SourceReturnCrossing
noncomputable section
namespace DirectAligned

theorem preserve_level {W J : Space ≃ₜ Space} {A B : Space} {r : ℝ}
    (level : TransverseChordLevel W r A B)
    (fixed : ∀ v ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 (edge A B v), J y = y) :
    TransverseChordLevel (J.trans W) r A B := by
  obtain ⟨u,d⟩ := chord_level_under_fixed_germ (edge A B) (B-A) level.unique level.regular fixed
  exact ⟨u,d⟩

theorem private_collision_off_return {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) :
    Disjoint (closedArc K a l ∩ AlignedCut.sweep (K.curve b) (closedArc K r b))
      (edge (K.curve a) (K.curve b) '' Icc (0:ℝ) 1) := by
  apply (collision_off_line (fun v => (cut.core_line_meets_ends v).1)
    (fun v => (cut.core_line_meets_ends v).2)).mono_right
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,rfl⟩

theorem sphere_of_private_buffers {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHex : ¬ HasTrefoilHexagon K)
    {late early : Set Space} (cl : IsCompact late) (ce : IsCompact early)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve b) late) (closedArc K a l ∪ early))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve b) (closedArc K r b)) early) :
    ∃ W : Space ≃ₜ Space,
      (∀ x ∈ closedArc K r b ∪ late, ‖W x‖<1) ∧
      (∀ x ∈ closedArc K a l ∪ early, 1<‖W x‖) ∧
      TransverseChordLevel W 1 (K.curve a) (K.curve b) := by
  let B := K.curve b
  let A := K.curve a
  let I := closedArc K r b ∪ late
  let O := closedArc K a l ∪ early
  let D := AlignedCut.sweep B I
  let line := edge A B '' Icc (0:ℝ) 1
  let M : Space := (1/2:ℝ) • (K.curve a + K.curve l)
  have ci : IsCompact I := (compact_source_loop K r b).union cl
  have co : IsCompact O := (compact_source_loop K a l).union ce
  have cd : IsCompact D := compact_sweep B ci
  have cLine : IsCompact line := isCompact_Icc.image (show Continuous (edge A B) by unfold edge; fun_prop)
  have hit : O ∩ D = closedArc K a l ∩ AlignedCut.sweep B (closedArc K r b) :=
    private_intersection lateClear earlyClear
  have subset_sweep (U : Set Space) : U ⊆ AlignedCut.sweep B U := by
    intro x hx; exact ⟨1,by simp,x,hx,by simp⟩
  have away : Disjoint (O ∩ D) (I ∪ line) := by
    apply disjoint_union_right.mpr
    constructor
    · rw [hit]
      apply Set.disjoint_left.mpr
      rintro x ⟨ht,hs⟩ (hin|hedit)
      · exact Set.disjoint_left.mp cut.disjointLoops ht hin
      · exact Set.disjoint_left.mp lateClear (subset_sweep late hedit) (.inl ht)
    · rw [hit]; exact private_collision_off_return cut
  have available : ∀ η>0, ∃ e∈Ioo (0:ℝ) η, Disjoint D (shifted M e '' O) := by
    have noRev : ¬HasTrefoilHexagon (reverseSource K) := fun h => noHex (trexagon_of_reversed_source h)
    intro η ep
    have lateR : Disjoint (AlignedCut.sweep ((reverseSource K).curve (-b)) late)
        (closedArc (reverseSource K) (-l) (-a) ∪ early) := by
      rw [reverse_closedArc]
      simpa only [reverseSource,neg_neg] using! lateClear
    have earlyR : Disjoint (AlignedCut.sweep ((reverseSource K).curve (-b))
        (closedArc (reverseSource K) (-b) (-r))) early := by
      rw [reverse_closedArc]
      simpa only [reverseSource,neg_neg] using! earlyClear
    obtain ⟨δ,hδ,clears⟩ := protected_radial_clear_at_all_small_scales
      (reversed_private_cut cut) noRev cl ce lateR earlyR
    obtain ⟨e,positive,small⟩ := exists_between (lt_min hδ.1 ep)
    have dis := clears e ⟨positive,small.trans_le (min_le_left δ η)⟩
    rw [reverse_closedArc,reverse_closedArc] at dis
    exact ⟨e,⟨positive,small.trans_le (min_le_right δ η)⟩,
      by simpa only [D,I,O,M,B,reverseSource,neg_neg] using! dis⟩
  obtain ⟨J,fix,clear⟩ := localize_shift M co cd.isClosed (ci.union cLine).isClosed away available
  have pin (v) (hv : v∈Icc (0:ℝ) 1) := fix (edge A B v) (Or.inr (mem_image_of_mem _ hv))
  have bIn : B ∈ I := .inl (.inl ⟨b,right_mem_Icc.mpr cut.order.2.2.1.le,rfl⟩)
  have aOut : A ∈ O := .inl (.inl ⟨a,left_mem_Icc.mpr cut.order.1.le,rfl⟩)
  have aFix : J A = A := by simpa [edge] using! (pin 0 (by simp)).self_of_nhds
  obtain ⟨W,low,high,level⟩ := sphere_on_clear_source_cone ci (co.image J.continuous) bIn
    (show A ∈ J '' O from ⟨A,aOut,aFix⟩) clear
  refine ⟨J.trans W,?_,?_,preserve_level level.reverse pin⟩
  · intro x hx
    change ‖W (J x)‖<1
    rw [(fix x (.inl hx)).self_of_nhds]
    exact low x hx
  · intro x hx
    exact high (J x) (mem_image_of_mem J hx)

theorem exclude_event_of_private_buffers {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    {l r : ℝ} {G : GoodCut K} (cut : PrivateCut K E.a l r E.b G)
    (noHex : ¬HasTrefoilHexagon K) {late early : Set Space}
    (cl : IsCompact late) (ce : IsCompact early)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve E.b) late) (closedArc K E.a l ∪ early))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve E.b) (closedArc K r E.b)) early)
    (inLate : C.componentTrace E.b true ⊆ closedArc K r E.b ∪ late)
    (inEarly : C.componentTrace E.b false ⊆ closedArc K E.a l ∪ early) : False := by
  obtain ⟨W,lo,hi,level⟩ := sphere_of_private_buffers cut noHex cl ce lateClear earlyClear
  exact Event.no_crossing_isotopy E (crossing_of_source_return_sphere C fan aff W one_pos true
    (fun x h => lo x (inLate h)) (fun x h => hi x (inEarly h)) level.unique level.regular)

end DirectAligned
end
end Trefoil.OneHole.Extraction
