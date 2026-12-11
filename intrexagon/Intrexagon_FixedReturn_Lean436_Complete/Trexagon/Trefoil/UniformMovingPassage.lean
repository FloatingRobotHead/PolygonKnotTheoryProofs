import TrexagonCompat
import Trefoil.ClassifiedEndpointCuts
import Trefoil.CommonMovingSmoothing
import Trefoil.PhysicalBandSphereData
import Trefoil.RetainedChordIncidence

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

noncomputable def FrequentEventSplits {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow) : Prop :=
  ∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
    (∃ cut : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 cut) ∧
      PhysicalWall.EverySpectatorEditSplits K C.i E z

noncomputable def FavorableUnaligned (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (M : ChordFocusModel K a t G.u G.z) : Prop :=
  G.u ∈ physicalSites K a t ∧ G.z ∈ Ioo (0:ℝ) 1 ∧ 0 < M.focus.vertical 0 ∧
    ¬Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t)

theorem classified_uniform_closure_and_edits (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (M : ChordFocusModel K a t G.u G.z) (order : OriginalFocusOrder D G M)
    (selected : Selected K a t i) (noHex : ¬HasTrefoilHexagon K) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        simpleClosure K E.a (E.D.cut C.i).1 ∧
          ((FrequentEventSplits C ∧ Disjoint (closedArc K E.a (E.D.cut C.i).1)
            (closedArc K (E.D.cut C.i).2 E.b)) ∨ FavorableUnaligned D G M) := by
  have turn := selected.loss.in_source_turn
  obtain ⟨d,dp,early⟩ := early_closure_on_all_events (i:=i) D turn.2
  by_cases aligned : Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t)
  · obtain ⟨s,sp,splits⟩ := all_aligned_event_spectator_edits selected.anchor turn selected.exposed noHex aligned selected.active
    obtain ⟨q,qp,apart⟩ := aligned_event_closures_disjoint D selected.active turn.2 aligned
    refine ⟨min d (min s q),lt_min dp (lt_min sp qp),fun E loc C => ?_⟩
    exact ⟨early E (loc.mono (min_le_left ..)) C,.inl
      ⟨splits E (loc.mono ((min_le_right ..).trans (min_le_left ..))) C,
       apart E (loc.mono ((min_le_right ..).trans (min_le_right ..))) C⟩⟩
  · have exceptional : FavorableUnaligned D G M := by
      rcases order.2.2 with ⟨_,same⟩ | ⟨site,long,_,⟨pos,_⟩ | ⟨_,same⟩⟩
      · exact (aligned same).elim
      · exact ⟨site,long,pos,aligned⟩
      · exact (aligned same).elim
    exact ⟨d,dp,fun E loc C => ⟨early E loc C,.inr exceptional⟩⟩

noncomputable def LastTransverseSite (K : AnalyticKnot) (a t i : ℝ) : Prop :=
  (∀ j ∈ physicalSites K a t, j ≤ i) ∧
    LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]

structure RemainingMovingGeometry (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (M : ChordFocusModel K a t G.u G.z) (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) : Prop where
  lateRegular : ¬LastTransverseSite K a t i → ¬contact K (E.D.cut C.i).2 E.b
  exceptional : FavorableUnaligned D G M → FrequentEventSplits C ∧
    Disjoint (K.curve '' Icc E.a (E.D.cut C.i).1)
      (edge (K.curve E.b) (K.curve (E.D.cut C.i).2) '' Ioo 0 1) ∧
    Disjoint (edge (K.curve (E.D.cut C.i).1) (K.curve E.a) '' Ioo 0 1)
      (K.curve '' Icc (E.D.cut C.i).2 E.b)
  earlyOnChord : OnChordRoomClear E i (sourceChord K (a,i)) (sourceChord K (PhysicalWall.eventMarks E C.i).1)
  lateOnChord : OnChordRoomClear E i (sourceChord K (i,t)) (sourceChord K (PhysicalWall.eventMarks E C.i).2)
  strips : CapStripClear C
  spheres : SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) →
    CompatibleSliceSpheres C true

theorem uniform_event_comparisons_of_remaining (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (M : ChordFocusModel K a t G.u G.z) (order : OriginalFocusOrder D G M)
    (selected : Selected K a t i) (noHex : ¬HasTrefoilHexagon K)
    (remaining : ∃ s > 0, ∀ E : Event K, LocalizedLoss K a t i s E →
      ∃ C : MarkedCrossingChart E.toCrossingWindow, MovingEventInputs D G E C i ∧
        RemainingMovingGeometry D G M E C i) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ η > 0, ∃ d ∈ Ioo (0:ℝ) η, ∃ P : EventComparison E,
        P.leftTime = E.b-d ∧ P.rightTime = E.b+d := by
  obtain ⟨s,sp,charts⟩ := remaining
  obtain ⟨ρ,rp,cuts⟩ := classified_uniform_closure_and_edits D G M order selected noHex
  obtain ⟨d,dp,clearance⟩ := localized_chord_clearance_iff (K:=K) (i:=i) selected.loss.in_source_turn.2
  have autoLate : ∃ k > 0, ∀ E : Event K, LocalizedLoss K a t i k E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        LastTransverseSite K a t i → simpleClosure K (E.D.cut C.i).2 E.b := by
    by_cases last : LastTransverseSite K a t i
    · obtain ⟨k,kp,good⟩ := late_closure_at_last_site D selected.active selected.loss.in_source_turn.2 last.1 last.2
      exact ⟨k,kp,fun E loc C _ => good E loc C⟩
    · exact ⟨1,one_pos,fun _ _ _ impossible => (last impossible).elim⟩
  obtain ⟨k,kp,regular⟩ := autoLate
  let δ := min s (min ρ d)
  have positive : 0 < δ := lt_min sp (lt_min rp dp)
  refine ⟨min δ k,lt_min positive kp,?_⟩
  intro E atScale
  have loc : LocalizedLoss K a t i δ E := atScale.mono (min_le_left ..)
  obtain ⟨C,inputs,geom⟩ := charts E (loc.mono (min_le_left ..))
  obtain ⟨early,which⟩ := cuts E (loc.mono ((min_le_right ..).trans (min_le_left ..))) C
  obtain ⟨left,right⟩ := clearance E (loc.mono ((min_le_right ..).trans (min_le_right ..)))
  have label := C.active_site_eq loc
  have lo := geom.earlyOnChord
  have hi := geom.lateOnChord
  rw [label] at lo hi
  obtain ⟨al,li,ir,rl⟩ := E.D.order C.i C.site
  obtain ⟨_,lp,pb,bq,qr,ra⟩ := E.times
  have late : simpleClosure K (E.D.cut C.i).2 E.b := by
    by_cases last : LastTransverseSite K a t i
    · exact regular E (atScale.mono (min_le_right ..)) C last
    · exact (simpleClosure_iff_no_contact (rl.trans (lp.trans pb)) (by linarith)).mpr (geom.lateRegular last)
  obtain ⟨edited,apart⟩ := which.elim id (fun exceptional =>
    let work := geom.exceptional exceptional
    ⟨work.1,(event_closures_disjoint_iff E C).mpr work.2⟩)
  have base : ProtectedEventClosures C i := ⟨early,late,apart,by simpa only [label] using! left.mpr lo,
    by simpa only [label] using! right.mpr hi⟩
  obtain ⟨_,_,H,_,Q,rad,pos,_,_,inside,outside,_⟩ :=
    inputs.common_cap_motion_and_smoothing base edited geom.strips
  have split : SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) :=
    ⟨(H 1).trans Q,rad,pos,inside,outside⟩
  have band := (compatible_slice_spheres_iff C true).mp (geom.spheres split)
  obtain ⟨U,near,status⟩ := moving_event_status_near D loc C split band
  intro η hp
  obtain ⟨d,di,P,x,y,_,_⟩ := eventComparison_of_punctured_status E near status hp
  exact ⟨d,di,P,x,y⟩

noncomputable def RemainingMovingSupply : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ), ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
    Selected K a t i → SiteCondition .movingFocus K a t i → Facts .movingFocus K a t i →
    ∃ (D : ContactRuling K a t) (G : RegressionHit D.tracking) (M : ChordFocusModel K a t G.u G.z),
      OriginalFocusOrder D G M ∧
      ∃ s > 0, ∀ E : Event K, LocalizedLoss K a t i s E →
        ∃ C : MarkedCrossingChart E.toCrossingWindow,
          MovingEventInputs D G E C i ∧ RemainingMovingGeometry D G M E C i

theorem moving_focus_exclusion_of_remaining (supply : RemainingMovingSupply) :
    MovingFocusComparisonSupply ∧ CaseExclusion Facts .movingFocus := by
  have compare : MovingFocusComparisonSupply := by
    intro K a t i knotted noHex selected sites facts
    obtain ⟨D,G,M,order,remaining⟩ := supply K a t i knotted noHex selected sites facts
    obtain ⟨δ,pos,all⟩ := uniform_event_comparisons_of_remaining D G M order selected noHex remaining
    refine ⟨δ,pos,?_⟩
    intro E loc
    obtain ⟨_,_,P,_⟩ := all E loc 1 one_pos
    exact ⟨P⟩
  exact ⟨compare,movingFocus_exclusion compare⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
