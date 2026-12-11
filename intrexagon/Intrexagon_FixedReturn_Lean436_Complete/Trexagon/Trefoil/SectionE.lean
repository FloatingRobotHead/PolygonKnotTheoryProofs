import TrexagonCompat
import Trefoil.MovingFocusIncidences
import Trefoil.MovingFocusRoomOrder
import Trefoil.MovingFocusBandWitness
import Trefoil.MovingFocusSection
import Trefoil.ClassifiedEndpointCuts

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9 FocusCases PhysicalWall
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ} {E : Event K}

inductive SectionEDefect (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) : Prop
  | lateHit (s : ℝ) (hs : s∈Icc (E.D.cut C.i).2 E.b)
      (hit : K.curve s ∈ edge (K.curve E.b) (K.curve (E.D.cut C.i).2) '' Ioo 0 1)
  | earlyRoom (j : ℝ) (hj : j∈E.D.sites.erase i) (x : Space)
      (onChord : x∈sourceChord K (eventMarks E C.i).1) (inRoom : x∈closure (E.D.room j))
  | lateRoom (j : ℝ) (hj : j∈E.D.sites.erase i) (x : Space)
      (onChord : x∈sourceChord K (eventMarks E C.i).2) (inRoom : x∈closure (E.D.room j))
  | strip (u : ℝ) (hu : u∈Ioo C.centralUpperFraction 1) (x : Space)
      (onStrip : let P := K.curve (E.D.cut C.i).1
                 let Q := K.curve (E.D.cut C.i).2
                 let X := edge P Q C.v
                 x∈movingStrip X (K.curve E.a) P C.centralLowerFraction u ∪
                   movingStrip X (K.curve E.b) Q C.centralLowerFraction u)
      (exterior : x∈C.centralEditedExterior)

structure SectionEClear (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) : Prop where
  lateSimple : simpleClosure K (E.D.cut C.i).2 E.b
  earlyClear : Disjoint (sourceChord K (eventMarks E C.i).1) (spectatorProtection E i)
  lateClear : Disjoint (sourceChord K (eventMarks E C.i).2) (spectatorProtection E i)
  strips : CapStripClear C

theorem sectionE_clear_iff (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) :
    SectionEClear C i ↔ ¬SectionEDefect C i := by
  constructor
  · intro good bad
    cases bad with
    | lateHit s hs hit => exact disjoint_left.mp good.lateSimple hit ⟨s,hs,rfl⟩
    | earlyRoom j hj x hit room =>
      exact disjoint_left.mp good.earlyClear hit (mem_iUnion₂.mpr ⟨j,hj,room⟩)
    | lateRoom j hj x hit room =>
      exact disjoint_left.mp good.lateClear hit (mem_iUnion₂.mpr ⟨j,hj,room⟩)
    | strip u hu x hit exterior => exact disjoint_left.mp (good.strips u hu) hit exterior
  · intro none
    refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_⟩
    · rintro _ hit ⟨s,hs,rfl⟩
      exact none (.lateHit s hs hit)
    · intro x hit room
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp room
      exact none (.earlyRoom j hj x hit hx)
    · intro x hit room
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp room
      exact none (.lateRoom j hj x hit hx)
    · intro u hu
      exact disjoint_left.mpr (fun {x} hit exterior => none (.strip u hu x hit exterior))

structure SectionETests (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) where
  plane : Space →L[ℝ] ℝ
  level : ℝ
  hits : Finset ℝ
  capParameter : Bool → Space → Space → ℝ
  pair : Bool → (E.D.sites.erase i) → Space × Space

structure SectionETests.Pass {C : MarkedCrossingChart E.toCrossingWindow} {i : ℝ}
    (T : SectionETests C i) : Prop where
  late : ∀ s∈T.hits, s∈Icc (E.D.cut C.i).2 E.b →
    K.curve s∉edge (K.curve E.b) (K.curve (E.D.cut C.i).2) '' Ioo 0 1
  rooms : ∀ e j, 0 < dist (T.pair e j).1 (T.pair e j).2
  retained : ∀ s∈T.hits, s∈E.D.retainedParams E.b → K.curve s∉C.physicalCapRegion
  edits : ∀ j∈E.D.sites.erase C.i, ∀ e : Bool,
    let U := K.curve (E.D.cut j).1
    let V := K.curve (E.D.cut j).2
    let q := T.capParameter e U V
    q∈Icc (0:ℝ) 1 → edge U V q∉C.labelledCapRegion e

theorem sectionE_finite_tests {δ : ℝ} (loc : LocalizedLoss K a t i δ E)
    (C : MarkedCrossingChart E.toCrossingWindow) :
    ∃ T : SectionETests C i, T.plane≠0 ∧
      (∀ s, s∈T.hits ↔ s∈Icc E.a E.b ∧ T.plane (K.curve s)=T.level) ∧
      (∀ e j, (T.pair e j).1∈sectionEChord C e ∧ (T.pair e j).2∈closure (E.D.room j) ∧
        ∀ x∈sectionEChord C e, ∀ y∈closure (E.D.room j),
          dist (T.pair e j).1 (T.pair e j).2 ≤ dist x y) ∧
      (T.Pass ↔ SectionEClear C i) := by
  obtain ⟨N,d,hits,pick,nz,plane,late,strips⟩ := C.late_closure_and_strips_tests
  obtain ⟨pair,best,gaps⟩ := nearest_spectator_room_pairs loc C
  let T : SectionETests C i := ⟨N,d,hits,pick,pair⟩
  refine ⟨T,nz,plane,best,?_⟩
  constructor
  · intro pass
    exact ⟨late.mpr pass.late,(gaps false).mpr (pass.rooms false),(gaps true).mpr (pass.rooms true),
      strips.mpr ⟨pass.retained,pass.edits⟩⟩
  · intro clear
    have cap := strips.mp clear.strips
    refine ⟨late.mp clear.lateSimple,?_,cap.1,cap.2⟩
    intro e
    cases e
    · exact (gaps false).mp clear.earlyClear
    · exact (gaps true).mp clear.lateClear

structure SectionESource (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (M : ChordFocusModel K a t G.u G.z) (i : ℝ) : Prop where
  rank : rulingDet K D.tracking.endpoint a = 0
  order : OriginalFocusOrder D G M
  cuts : ∃ u∈physicalSites K a t, (G.u=t ∧ u=i ∨ G.u∈Ioo a t ∧ u=G.u) ∧
    ∀ η>0, ∃ h₀>0, ∀ h∈Ioo (0:ℝ) h₀, ∃ d : ℝ, |d-t|<η ∧ TransverseSourceCut K a u h d

structure SectionEBase (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) : Prop where
  inputs : MovingEventInputs D G E C i
  edits : FrequentEventSplits C
  early : simpleClosure K E.a (E.D.cut C.i).1
  apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b)

noncomputable def SectionEBandObstruction (C : MarkedCrossingChart E.toCrossingWindow) : Prop :=
  Nonempty (Slide.SourceFan K E.a E.b) ∧ ∃ (W : Space ≃ₜ Space) (ρ : ℝ), 0 < ρ ∧
    MapsTo W (C.componentTrace E.b true) (ball 0 ρ) ∧
    MapsTo W (C.componentTrace E.b false) (closedBall 0 ρ)ᶜ ∧
    ∀ᶠ s in 𝓝[<] E.b, MissingPhysicalSpan C W ρ s

theorem sectionE_physical_alternatives
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) :
    ∃ (D : ContactRuling K a t) (G : RegressionHit D.tracking) (M : ChordFocusModel K a t G.u G.z),
      SectionESource D G M i ∧ ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
        ∃ C : MarkedCrossingChart E.toCrossingWindow, SectionEBase D G C i ∧
          (SectionEClear C i ∨ SectionEDefect C i ∧ SectionEBandObstruction C) := by
  obtain ⟨D,G,M,order,rank,charts⟩ := moving_focus_order_and_events sel facts nh
  have cuts := classified_moving_source_cuts D G sel nh
  have turn := sel.loss.in_source_turn
  have aligned : Aligned (source K a t) (axis K a t) := by
    rcases focus_terminal_or_retained D G M sel with terminal | site
    · exact G.endpoint_alignment_original D terminal sel.anchor turn nh
    · exact G.retained_alignment D sel.anchor turn site nh
  obtain ⟨d,dp,early⟩ := early_closure_on_all_events (i:=i) D turn.2
  obtain ⟨e,ep,edited⟩ := moving_focus_all_event_edits_and_disjointness D G sel nh
  obtain ⟨f,fp,split⟩ := aligned_smoothing_every_event D sel.anchor turn sel.exposed sel.active kn nh aligned
  let δ := min d (min e f)
  have pos : 0 < δ := lt_min dp (lt_min ep fp)
  refine ⟨D,G,M,⟨rank,order,cuts⟩,δ,pos,?_⟩
  intro E loc
  obtain ⟨C,inputs⟩ := charts δ E loc
  obtain ⟨frequent,apart⟩ := edited E (loc.mono ((min_le_right ..).trans (min_le_left ..))) C
  refine ⟨C,⟨inputs,frequent,early E (loc.mono (min_le_left ..)) C,apart⟩,?_⟩
  obtain ⟨tests,_,_,_,checked⟩ := sectionE_finite_tests loc C
  by_cases pass : tests.Pass
  · exact .inl (checked.mp pass)
  · have defect : SectionEDefect C i := by
      by_contra absent
      exact pass (checked.mpr ((sectionE_clear_iff C i).mpr absent))
    obtain ⟨W,ρ,rp,inside,outside⟩ :=
      split E (loc.mono ((min_le_right ..).trans (min_le_right ..))) C inputs.caps
    obtain ⟨fan⟩ := sourceFan_at_localized_event D loc
    exact .inr ⟨defect,⟨fan⟩,W,ρ,rp,inside,outside,
      missing_physical_span_on_left C fan W rp inside outside⟩

noncomputable def SectionE (K : AnalyticKnot) (a t i : ℝ) : Prop :=
  ∃ (D : ContactRuling K a t) (G : RegressionHit D.tracking) (M : ChordFocusModel K a t G.u G.z),
    SectionESource D G M i ∧ ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∃ C : MarkedCrossingChart E.toCrossingWindow, SectionEBase D G C i ∧ SectionEClear C i

theorem sectionE_of_band_spheres_on_defects
    (B : ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      SectionEDefect C i → UnknottedSliceBandSpheres C true)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) : SectionE K a t i := by
  obtain ⟨D,G,M,source,δ,pos,events⟩ := sectionE_physical_alternatives kn nh sel facts
  refine ⟨D,G,M,source,δ,pos,?_⟩
  intro E loc
  obtain ⟨C,base,cases⟩ := events E loc
  refine ⟨C,base,cases.resolve_right ?_⟩
  rintro ⟨defect,_,W,ρ,_,_,_,missing⟩
  exact incompatible_with_slice_spheres missing (B E C defect)

theorem sectionE_of_spanning_spheres (B : SplitResolutionSpanningSpheres)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) : SectionE K a t i :=
  sectionE_of_band_spheres_on_defects (fun E C _ => B.on_event E C true) kn nh sel facts

theorem sectionE_of_ordinary_comparison
    (B : ∀ E : Event K, OrdinarySplitComparison E.toCrossingWindow)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) : SectionE K a t i := by
  obtain ⟨D,G,M,source,δ,pos,events⟩ := sectionE_physical_alternatives kn nh sel facts
  refine ⟨D,G,M,source,δ,pos,?_⟩
  intro E loc
  obtain ⟨C,base,cases⟩ := events E loc
  refine ⟨C,base,cases.resolve_right ?_⟩
  rintro ⟨_,⟨fan⟩,W,ρ,rp,inside,outside,missing⟩
  have traces := C.smoothingCircles_trace.self_of_nhds.1
  have sep : SphereSeparated (range (C.smoothingCircle E.b true)) (range (C.smoothingCircle E.b false)) := by
    refine ⟨W,ρ,rp,?_,?_⟩
    · simpa only [(traces true).2] using! inside
    · simpa only [(traces false).2] using! outside
  obtain ⟨h,hp,compare⟩ := B E C fan true sep
  have left : Ioo (E.b-h) E.b ∈ 𝓝[<] E.b := Ioo_mem_nhdsLT (sub_lt_self _ hp)
  have right : Ioo E.b (E.b+h) ∈ 𝓝[>] E.b := Ioo_mem_nhdsGT (lt_add_of_pos_right _ hp)
  have regular : Ioo E.b E.q ∈ 𝓝[>] E.b := Ioo_mem_nhdsGT E.times.2.2.2.1
  obtain ⟨s,band,hs⟩ := (missing.and left).exists
  have rr : ∀ᶠ r in 𝓝[>] E.b, r∈Ioo E.b (E.b+h) ∧ r∈Ioo E.b E.q := inter_mem right regular
  obtain ⟨r,hr,hreg⟩ := rr.exists
  exact E.after r hreg ((compare s hs r hr).mp band.unknot)

theorem SectionE.original_event_rows (done : SectionE K a t i) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∃ C : MarkedCrossingChart E.toCrossingWindow, C.i=i ∧ FrequentEventSplits C ∧
        ∃ T : Set Space, T=spectatorProtection E i ∧ IsClosed T ∧
          (∀ j∈E.D.sites, j≠C.i → E.D.room j ⊆ T) ∧
          simpleClosure K E.a (E.D.cut C.i).1 ∧ simpleClosure K (E.D.cut C.i).2 E.b ∧
          Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b) ∧
          Disjoint (edge (K.curve E.a) (K.curve (E.D.cut C.i).1) '' Icc 0 1) T ∧
          Disjoint (edge (K.curve (E.D.cut C.i).2) (K.curve E.b) '' Icc 0 1) T ∧
          (∀ (e : Bool) (u : Time), C.endCap E.b (MarkedCrossingChart.face e) u =
            edge (E.D.editedSource (C.sourceFoot E.b e))
              (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ)) ∧
          CapStripClear C ∧ ProtectedEventClosures C i := by
  obtain ⟨_,_,_,_,δ,positive,events⟩ := done
  refine ⟨δ,positive,?_⟩
  intro E loc
  obtain ⟨C,base,clear⟩ := events E loc
  exact ⟨C,base.inputs.labels.chartSite,base.edits,spectatorProtection E i,rfl,
    spectatorProtection_closed E i,base.inputs.rooms,base.early,clear.lateSimple,base.apart,
    clear.earlyClear,clear.lateClear,base.inputs.caps,clear.strips,
    ⟨base.early,clear.lateSimple,base.apart,clear.earlyClear,clear.lateClear⟩⟩

theorem SectionE.all_chart_closure_rows (done : SectionE K a t i) :
    ∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        simpleClosure K (E.D.cut C.i).2 E.b ∧
        Disjoint (sourceChord K (eventMarks E C.i).1) (spectatorProtection E i) ∧
        Disjoint (sourceChord K (eventMarks E C.i).2) (spectatorProtection E i) := by
  obtain ⟨_,_,_,_,δ,hδ,events⟩ := done
  refine ⟨δ,hδ,?_⟩
  intro E loc C
  obtain ⟨C₀,base,clear⟩ := events E loc
  rw [(C.active_site_eq loc).trans base.inputs.labels.chartSite.symm]
  exact ⟨clear.lateSimple,clear.earlyClear,clear.lateClear⟩

theorem remainingMovingSupply_of_sectionE (B : SplitResolutionSpanningSpheres) :
    RemainingMovingSupply := by
  intro K a t i kn nh sel _ facts
  obtain ⟨D,G,M,source,δ,pos,events⟩ := sectionE_of_spanning_spheres B kn nh sel facts
  refine ⟨D,G,M,source.order,δ,pos,?_⟩
  intro E loc
  obtain ⟨C,base,clear⟩ := events E loc
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  obtain ⟨_,Lp,pb,bq,qR,Ra⟩ := E.times
  have contained (j) (hj : j∈E.D.sites) (ne : j≠i) :
      closure (E.D.room j) ⊆ spectatorProtection E i :=
    fun _ h => mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,h⟩
  exact ⟨C,base.inputs,fun _ => (simpleClosure_iff_no_contact (rL.trans (Lp.trans pb))
      (by linarith)).mp clear.lateSimple,
    fun _ => ⟨base.edits,(event_closures_disjoint_iff E C).mp base.apart⟩,
    fun j hj ne _ => clear.earlyClear.mono_right (contained j hj ne),
    fun j hj ne _ => clear.lateClear.mono_right (contained j hj ne),
    clear.strips,fun _ => (compatible_slice_spheres_iff C true).mpr (B.on_event E C true)⟩

theorem arbitrarily_small_room_and_band_obstructions
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .movingFocus K a t i) :
    ∀ η>0, ∃ E : Event K, LocalizedLoss K a t i η E ∧
      ∃ C : MarkedCrossingChart E.toCrossingWindow, C.i=i ∧
        (¬∃ T : Set Space, IsClosed T ∧ (∀ j∈E.D.sites, j≠i → E.D.room j ⊆ T) ∧
          Disjoint (sourceChord K (eventMarks E i).1) T ∧
          Disjoint (sourceChord K (eventMarks E i).2) T) ∧ SectionEBandObstruction C := by
  obtain ⟨_,_,_,_,δ,dp,events⟩ := sectionE_physical_alternatives kn nh sel facts
  intro η positive
  obtain ⟨E,loc,noProtector⟩ :=
    multiple_loss_obstructs_two_protected_chords sel (facts_multiple facts) (min η δ) (lt_min positive dp)
  obtain ⟨C,base,cases⟩ := events E (loc.mono (min_le_right ..))
  have active := base.inputs.labels.chartSite
  refine ⟨E,loc.mono (min_le_left ..),C,active,noProtector,?_⟩
  rcases cases with good | ⟨_,missing⟩
  · have early := good.earlyClear
    have late := good.lateClear
    rw [active] at early late
    exact (noProtector ((protected_chords_iff E i _ _).mpr ⟨early,late⟩)).elim
  · exact missing

end
end Trefoil.OneHole.Extraction.ProofBlocks
