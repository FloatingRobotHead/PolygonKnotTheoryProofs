import TrexagonCompat
import EventPrivateCuts
import ReversePrivateProtection
import Trefoil.ClassifiedEventSteps
import Trefoil.IsolatedBandSphere

namespace Trefoil.OneHole.Extraction.ProofBlocks

open Set Filter Metric Tangle
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {a t i ε : ℝ}

theorem sourceFan_at_localized_event (D : ContactRuling K a t) {E : CrossingWindow K}
    (loss : LocalizedLoss K a t i ε E) : Nonempty (Slide.SourceFan K E.a E.b) := by
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  have turn : E.b ∈ Ioo E.a (E.a+1) :=
    ⟨aL.trans (Lp.trans pb), bq.trans (qR.trans Ra)⟩
  rw [loss.anchor] at turn ⊢
  exact D.fans E.b turn

theorem moving_event_status_near (D : ContactRuling K a t) {E : Event K}
    (loss : LocalizedLoss K a t i ε E) (C : MarkedCrossingChart E.toCrossingWindow)
    (split : SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false))
    (spheres : UnknottedSliceBandSpheres C true) :
    ∃ U ∈ 𝓝[≠] E.b, ∀ s ∈ U, s < E.b → ∀ r ∈ U, E.b < r →
      (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family r)) := by
  obtain ⟨fan⟩ := sourceFan_at_localized_event D loss
  have traces := C.smoothingCircles_trace.self_of_nhds.1
  apply unknot_iff_of_eventually_split_band_sphere_label C fan true _ spheres
  simpa only [Bool.not_true, (traces true).2, (traces false).2] using! split

theorem regular_intervals_in_punctured_neighborhood (E : CrossingWindow K)
    {U : Set ℝ} (near : U ∈ 𝓝[≠] E.b) :
    ∃ h > 0, Ioo (E.b-h) E.b ⊆ U ∩ Ioo E.p E.b ∧
      Ioo E.b (E.b+h) ⊆ U ∩ Ioo E.b E.q := by
  obtain ⟨d,dp,within⟩ := Metric.mem_nhdsWithin_iff.mp near
  let h := min d (min (E.b-E.p) (E.q-E.b))
  have hp : 0 < h := lt_min dp (lt_min (sub_pos.mpr E.times.2.2.1)
    (sub_pos.mpr E.times.2.2.2.1))
  have hd : h ≤ d := min_le_left _ _
  have hl : h ≤ E.b-E.p := (min_le_right _ _).trans (min_le_left _ _)
  have hr : h ≤ E.q-E.b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h,hp,?_,?_⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := hx
    have dist : x ∈ ball E.b d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hi)]
      linarith
    exact ⟨within ⟨dist,hi.ne⟩,by constructor <;> linarith⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := hx
    have dist : x ∈ ball E.b d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr lo)]
      linarith
    exact ⟨within ⟨dist,lo.ne'⟩,by constructor <;> linarith⟩

theorem ordinary_comparison_on_regular_intervals {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) (first : Bool)
    (split : SphereSeparated (range (C.smoothingCircle E.b first))
      (range (C.smoothingCircle E.b (!first)))) (spheres : UnknottedSliceBandSpheres C first) :
    ∃ h > 0, ∀ s ∈ Ioo (E.b-h) E.b, ∀ r ∈ Ioo E.b (E.b+h),
      s ∈ Ioo E.p E.b ∧ r ∈ Ioo E.b E.q ∧ (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family r)) := by
  obtain ⟨U,near,status⟩ := unknot_iff_of_eventually_split_band_sphere_label C fan first split spheres
  obtain ⟨h,hp,left,right⟩ := regular_intervals_in_punctured_neighborhood E near
  refine ⟨h,hp,?_⟩
  intro s hs r hr
  have l := left hs
  have r' := right hr
  exact ⟨l.2,r'.2,status s l.1 l.2.2 r r'.1 r'.2.1⟩

theorem eventComparison_of_punctured_status (E : Event K) {U : Set ℝ}
    (near : U ∈ 𝓝[≠] E.b)
    (status : ∀ s ∈ U, s < E.b → ∀ r ∈ U, E.b < r →
      (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family r)))
    {η : ℝ} (positive : 0 < η) :
    ∃ d ∈ Ioo (0 : ℝ) η, ∃ P : EventComparison E,
      P.leftTime = E.b-d ∧ P.rightTime = E.b+d ∧ P.leftTime ∈ U ∧ P.rightTime ∈ U := by
  obtain ⟨h,hp,left,right⟩ := regular_intervals_in_punctured_neighborhood E.toCrossingWindow near
  let d := min h η / 2
  have dp : 0 < d := half_pos (lt_min hp positive)
  have small : d < min h η := half_lt_self (lt_min hp positive)
  have dh := small.trans_le (min_le_left h η)
  have l := left (show E.b-d ∈ Ioo (E.b-h) E.b from
    ⟨sub_lt_sub_left dh E.b, sub_lt_self _ dp⟩)
  have r := right (show E.b+d ∈ Ioo E.b (E.b+h) from
    ⟨lt_add_of_pos_right _ dp, add_lt_add_right dh E.b⟩)
  exact ⟨d,⟨dp,small.trans_le (min_le_right h η)⟩,
    ⟨E.b-d,E.b+d,l.2,r.2,status _ l.1 l.2.2 _ r.1 r.2.1⟩,rfl,rfl,l.1,r.1⟩

structure ProtectedEventClosures {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) : Prop where
  earlySimple : simpleClosure K E.a (E.D.cut C.i).1
  lateSimple : simpleClosure K (E.D.cut C.i).2 E.b
  apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b)
  earlyClear : Disjoint (edge (K.curve E.a) (K.curve (E.D.cut C.i).1) '' Icc 0 1)
    (spectatorProtection E i)
  lateClear : Disjoint (edge (K.curve (E.D.cut C.i).2) (K.curve E.b) '' Icc 0 1)
    (spectatorProtection E i)

theorem MovingEventInputs.protected_closure_motion {D : ContactRuling K a t}
    {G : RegressionHit D.tracking} {E : Event K} {C : MarkedCrossingChart E.toCrossingWindow}
    (inputs : MovingEventInputs D G E C i) (base : ProtectedEventClosures C i) :
    ∀ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i), ∀ cut : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 cut →
      ∃ H : Space ≃ₜ Space, (∀ x∈spectatorProtection E i, H x=x) ∧
        (∀ J : Finset ℝ, J ⊆ E.D.earlierSites C.i →
          H '' multiShortcut K E.a (E.D.cut C.i).1 J E.D.cut =
            multiShortcut K z.1.1 z.1.2 J E.D.cut) ∧
        (∀ F : Finset ℝ, F ⊆ E.D.laterSites C.i →
          H '' multiShortcut K (E.D.cut C.i).2 E.b F E.D.cut =
            multiShortcut K z.2.1 z.2.2 F E.D.cut) :=
  FocusCases.event_mark_protected_motion E.nonplanar E C.site base.earlySimple base.lateSimple
    base.apart inputs.compact.isClosed base.earlyClear base.lateClear inputs.rooms

theorem MovingEventInputs.frequent_private_splits_iff_fixed {D : ContactRuling K a t}
    {G : RegressionHit D.tracking} {E : Event K} {C : MarkedCrossingChart E.toCrossingWindow}
    (inputs : MovingEventInputs D G E C i) (base : ProtectedEventClosures C i) :
    (∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
      (∃ cut : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 cut) ∧
        PhysicalWall.EverySpectatorEditSplits K C.i E z) ↔
      PhysicalWall.EverySpectatorEditSplits K C.i E (PhysicalWall.eventMarks E C.i) := by
  constructor
  · exact FocusCases.event_mark_spectator_splittings E.nonplanar E C.site
      base.earlySimple base.lateSimple base.apart inputs.compact.isClosed
      base.earlyClear base.lateClear inputs.rooms
  · intro fixed
    have cuts : ∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
        ∃ cut : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 cut :=
      E.private_cuts_at_chart C
    apply (cuts.and_eventually (inputs.protected_closure_motion base)).mono
    rintro z ⟨⟨cut,privateCut⟩,motion⟩
    obtain ⟨H,_,early,late⟩ := motion cut privateCut
    refine ⟨⟨cut,privateCut⟩,?_⟩
    intro F J hF hJ
    have Fsub : F ⊆ E.D.laterSites C.i := fun j hj => Finset.mem_filter.mpr (hF j hj)
    have Jsub : J ⊆ E.D.earlierSites C.i := fun j hj => Finset.mem_filter.mpr (hJ j hj)
    exact (MovingFocus.sphereSeparated_iff_of_labelled_images H (late F Fsub) (early J Jsub)).mp
      (fixed F J hF hJ)

theorem unedited_event_closures_split (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (noHex : ¬HasTrefoilHexagon K)
    (earlySimple : simpleClosure K E.a (E.D.cut C.i).1)
    (lateSimple : simpleClosure K (E.D.cut C.i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b)) :
    SphereSeparated (multiShortcut K (E.D.cut C.i).2 E.b ∅ E.D.cut)
      (multiShortcut K E.a (E.D.cut C.i).1 ∅ E.D.cut) := by
  have emptyCut (u v : ℝ) : multiShortcut K u v ∅ E.D.cut = closedArc K u v := by
    simp [multiShortcut,cutExterior,returnEdge,closedArc,shortcut, Set.Icc]
  rw [emptyCut,emptyCut]
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have Lb := E.times.2.1.trans E.times.2.2.1
  have span := E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  have nearby := FocusCases.paired_closures_persistence E.nonplanar al (li.trans ir)
    (rL.trans Lb) span earlySimple lateSimple apart (T := ∅) isClosed_empty (by simp) (by simp)
  obtain ⟨z,⟨cut,privateCut⟩,move⟩ := ((E.private_cuts_at_chart C).and_eventually nearby).exists
  obtain ⟨H,_,early,late⟩ := move privateCut.firstSimple privateCut.secondSimple
  exact (MovingFocus.sphereSeparated_iff_of_labelled_images H late early).mpr
    (private_loops_split_from_last privateCut noHex)

theorem MovingEventInputs.frequent_private_splits_iff_nonempty_edits {D : ContactRuling K a t}
    {G : RegressionHit D.tracking} {E : Event K} {C : MarkedCrossingChart E.toCrossingWindow}
    (inputs : MovingEventInputs D G E C i) (base : ProtectedEventClosures C i)
    (noHex : ¬HasTrefoilHexagon K) :
    (∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
      (∃ cut : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 cut) ∧
        PhysicalWall.EverySpectatorEditSplits K C.i E z) ↔
    ∀ F J : Finset ℝ, (∀ j ∈ F, j ∈ E.D.sites ∧ C.i < j) →
      (∀ j ∈ J, j ∈ E.D.sites ∧ j < C.i) → (F.Nonempty ∨ J.Nonempty) →
      SphereSeparated (multiShortcut K (E.D.cut C.i).2 E.b F E.D.cut)
        (multiShortcut K E.a (E.D.cut C.i).1 J E.D.cut) := by
  rw [inputs.frequent_private_splits_iff_fixed base]
  constructor
  · intro fixed F J hF hJ _
    exact fixed F J hF hJ
  · intro edited F J hF hJ
    rcases F.eq_empty_or_nonempty with rfl | someF
    · rcases J.eq_empty_or_nonempty with rfl | someJ
      · exact unedited_event_closures_split E C noHex base.earlySimple base.lateSimple base.apart
      · exact edited _ _ hF hJ (Or.inr someJ)
    · exact edited _ _ hF hJ (Or.inl someF)

theorem MovingEventInputs.comparison_of_fixed_splits {D : ContactRuling K a t}
    {G : RegressionHit D.tracking} {E : Event K} {C : MarkedCrossingChart E.toCrossingWindow}
    (inputs : MovingEventInputs D G E C i) (loss : LocalizedLoss K a t i ε E)
    (base : ProtectedEventClosures C i)
    (fixed : PhysicalWall.EverySpectatorEditSplits K C.i E (PhysicalWall.eventMarks E C.i))
    (clear : ∀ u ∈ Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
        C.centralEditedExterior)
    (spheres : UnknottedSliceBandSpheres C true) {η : ℝ} (positive : 0 < η) :
    ∃ d ∈ Ioo (0 : ℝ) η, ∃ P : EventComparison E,
      P.leftTime = E.b-d ∧ P.rightTime = E.b+d := by
  have frequent := (inputs.frequent_private_splits_iff_fixed base).mpr fixed
  have split := inputs.central_split E.nonplanar base.earlySimple base.lateSimple base.apart
    base.earlyClear base.lateClear frequent clear
  obtain ⟨U,near,status⟩ := moving_event_status_near D loss C split spheres
  obtain ⟨d,hd,P,l,r,_,_⟩ := eventComparison_of_punctured_status E near status positive
  exact ⟨d,hd,P,l,r⟩

theorem eventComparisons_at_common_scale (D : ContactRuling K a t)
    {splitScale bandScale : ℝ} (splitPositive : 0 < splitScale) (bandPositive : 0 < bandScale)
    (splits : ∀ E : Event K, LocalizedLoss K a t i splitScale E →
      ∃ C : MarkedCrossingChart E.toCrossingWindow,
        SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false))
    (bands : ∀ E : Event K, LocalizedLoss K a t i bandScale E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) →
        UnknottedSliceBandSpheres C true) :
    0 < min splitScale bandScale ∧ ∀ E : Event K,
      LocalizedLoss K a t i (min splitScale bandScale) E → Nonempty (EventComparison E) := by
  refine ⟨lt_min splitPositive bandPositive,?_⟩
  intro E loss
  obtain ⟨C,split⟩ := splits E (loss.mono (min_le_left _ _))
  have sphere := bands E (loss.mono (min_le_right _ _)) C split
  obtain ⟨U,near,status⟩ := moving_event_status_near D loss C split sphere
  obtain ⟨_,_,P,_⟩ := eventComparison_of_punctured_status E near status zero_lt_one
  exact ⟨P⟩

theorem movingFocusComparisonSupply_of_uniform_split_and_bands
    (geometry : ∀ (K : AnalyticKnot) (a t i : ℝ),
      ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K → Chunk9.Selected K a t i →
      Chunk9.SiteCondition .movingFocus K a t i → Facts .movingFocus K a t i →
      (∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
        ∃ C : MarkedCrossingChart E.toCrossingWindow,
          SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false)) ∧
      (∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
        ∀ C : MarkedCrossingChart E.toCrossingWindow,
          SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) →
          UnknottedSliceBandSpheres C true)) : MovingFocusComparisonSupply := by
  intro K a t i knotted noHex selected sites facts
  obtain ⟨D,_,_⟩ := movingFocus_data facts
  obtain ⟨⟨ds,dsPos,splits⟩,⟨db,dbPos,bands⟩⟩ :=
    geometry K a t i knotted noHex selected sites facts
  exact ⟨min ds db,eventComparisons_at_common_scale D dsPos dbPos splits bands⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
