import TrexagonCompat
import Trefoil.AllEventSmoothing
import Trefoil.SharedPhysicalBandReduction
import Trefoil.CommonMovingSmoothing

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Metric Tangle Chunk9 FocusCases PhysicalWall
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {a t i : ℝ}

noncomputable def OrdinarySplitComparison (E : CrossingWindow K) : Prop :=
  ∀ (C : MarkedCrossingChart E), Slide.SourceFan K E.a E.b → ∀ first : Bool,
    SphereSeparated (range (C.smoothingCircle E.b first)) (range (C.smoothingCircle E.b (!first))) →
    ∃ h>0, ∀ l∈Ioo (E.b-h) E.b, ∀ r∈Ioo E.b (E.b+h),
      (IsUnknot (E.D.family l) ↔ IsUnknot (E.D.family r))

theorem ordinarySplitComparison_of_spheres {E : CrossingWindow K}
    (spheres : ∀ (C : MarkedCrossingChart E) (first : Bool), CompatibleSliceSpheres C first) :
    OrdinarySplitComparison E := by
  intro C fan first split
  obtain ⟨h,hp,compare⟩ := ordinary_comparison_from_physical_spheres C fan first split (spheres C first)
  exact ⟨h,hp,fun l hl r hr => (compare l hl r hr).2.2⟩

theorem moving_focus_surgery_on_every_event
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∃ C : MarkedCrossingChart E.toCrossingWindow, C.i=i ∧ Nonempty (Slide.SourceFan K E.a E.b) ∧
      ∃ (W : Space ≃ₜ Space) (ρ : ℝ), 0<ρ ∧
        MapsTo W (C.componentTrace E.b true) (ball 0 ρ) ∧
        MapsTo W (C.componentTrace E.b false) (closedBall 0 ρ)ᶜ ∧
        ∃ h>0, E.p≤E.b-h ∧ E.b+h≤E.q ∧
          ∀ s∈Ioo (E.b-h) (E.b+h), LabelledSmoothingSlice C W ρ s := by
  obtain ⟨D,_,⟨G⟩⟩ := movingFocus_data facts
  obtain ⟨model⟩ := chord_focus_model D G
  have ht := sel.loss.in_source_turn
  have aligned : Aligned (source K a t) (axis K a t) := by
    rcases focus_terminal_or_retained D G model sel with terminal|site
    · exact G.endpoint_alignment_original D terminal sel.anchor ht nh
    · exact G.retained_alignment D sel.anchor ht site nh
  obtain ⟨δ,dp,all⟩ := aligned_smoothing_every_event D sel.anchor ht sel.exposed sel.active kn nh aligned
  refine ⟨δ,dp,?_⟩
  intro E loc
  have anchor : E.a=a := loc.anchor
  obtain ⟨C,caps⟩ := exposed_event_straight_caps E (anchor.symm ▸ sel.exposed)
  obtain ⟨W,ρ,rp,inside,outside⟩ := all E loc C caps
  exact ⟨C,C.active_site_eq loc,sourceFan_at_localized_event D loc,W,ρ,rp,inside,outside,
    labelled_smoothing_interval C W inside outside⟩

theorem moving_focus_comparisons_at_every_tolerance
    (ordinary : ∀ E : Event K, OrdinarySplitComparison E.toCrossingWindow)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ η>0, ∃ d∈Ioo (0:ℝ) η, ∃ P : EventComparison E,
        P.leftTime=E.b-d ∧ P.rightTime=E.b+d := by
  obtain ⟨δ,dp,geometry⟩ := moving_focus_surgery_on_every_event kn nh sel facts
  refine ⟨δ,dp,?_⟩
  intro E loc
  obtain ⟨C,_,⟨fan⟩,W,ρ,rp,inside,outside,s,sp,leftBound,rightBound,_⟩ := geometry E loc
  have traces := C.smoothingCircles_trace.self_of_nhds.1
  have split : SphereSeparated (range (C.smoothingCircle E.b true)) (range (C.smoothingCircle E.b false)) := by
    rw [(traces true).2,(traces false).2]
    exact ⟨W,ρ,rp,inside,outside⟩
  obtain ⟨h,hp,compare⟩ := ordinary E C fan true split
  intro η ep
  let d := min η (min h s)/2
  have bounds : 0<d ∧ d<min η (min h s) :=
    ⟨half_pos (lt_min ep (lt_min hp sp)),half_lt_self (lt_min ep (lt_min hp sp))⟩
  have dh : d<h := bounds.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have ds : d<s := bounds.2.trans_le ((min_le_right ..).trans (min_le_right ..))
  have leftSide := sub_lt_self E.b bounds.1
  have rightSide := lt_add_of_pos_right E.b bounds.1
  exact ⟨d,⟨bounds.1,bounds.2.trans_le (min_le_left ..)⟩,
    ⟨E.b-d,E.b+d,⟨leftBound.trans_lt (sub_lt_sub_left ds _),leftSide⟩,
      ⟨rightSide,(add_lt_add_right ds _).trans_le rightBound⟩,
      compare _ ⟨sub_lt_sub_left dh _,leftSide⟩ _ ⟨rightSide,add_lt_add_right dh _⟩⟩,rfl,rfl⟩

theorem moving_focus_M (ordinary : ∀ E : Event K, OrdinarySplitComparison E.toCrossingWindow)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∃ l r : ℝ, E.p<l ∧ l<E.b ∧ E.b<r ∧ r<E.q ∧
        (IsUnknot (E.D.family l) ↔ IsUnknot (E.D.family r)) := by
  obtain ⟨δ,dp,all⟩ := moving_focus_comparisons_at_every_tolerance ordinary kn nh sel facts
  refine ⟨δ,dp,?_⟩
  intro E loc
  obtain ⟨_,_,P,_,_⟩ := all E loc 1 one_pos
  exact ⟨P.leftTime,P.rightTime,P.leftInterior.1,P.leftInterior.2,
    P.rightInterior.1,P.rightInterior.2,P.sameStatus⟩

theorem moving_focus_section_of_ordinary_comparison
    (ordinary : ∀ (J : AnalyticKnot) (E : Event J), OrdinarySplitComparison E.toCrossingWindow) :
    MovingFocusComparisonSupply := by
  intro J a t i kn nh sel _ facts
  obtain ⟨δ,dp,all⟩ := moving_focus_comparisons_at_every_tolerance (ordinary J) kn nh sel facts
  refine ⟨δ,dp,?_⟩
  intro E loc
  obtain ⟨_,_,P,_,_⟩ := all E loc 1 one_pos
  exact ⟨P⟩

theorem moving_focus_section_of_spanning (spheres : SplitResolutionSpanningSpheres) :
    MovingFocusComparisonSupply :=
  moving_focus_section_of_ordinary_comparison (fun _ E =>
    ordinarySplitComparison_of_spheres (fun C first =>
      (compatible_slice_spheres_iff C first).mpr (spheres.on_event E C first)))

end
end Trefoil.OneHole.Extraction.ProofBlocks
