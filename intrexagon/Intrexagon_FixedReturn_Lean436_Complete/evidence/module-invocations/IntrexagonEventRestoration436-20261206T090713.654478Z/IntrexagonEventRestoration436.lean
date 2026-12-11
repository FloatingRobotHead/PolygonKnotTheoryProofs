import IntrexagonLocalBuffers436
import CentralAffineMarkedChart
import IntrexagonRelativeGraph436
import IntrexagonGraphCutData436
import IntrexagonFiniteRestoration436

/-!
# Restoring later chords without changing the essential event

The essential event and its original marked crossing chart are retained.
A homeomorphism restoring the later chords transports the smoothed traces;
the separating sphere is then pulled back through that homeomorphism.
Thus no new global resolved sweep, or new assertion of essentiality, is needed.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle EndpointBall
open scoped Topology
noncomputable section
open private track_in_ball from Trefoil.SpectatorTrackClearance

/-- Pull a separating sphere back through a restoration that fixes the return
locally. The theorem compares the original crossing family. -/
theorem crossing_of_restored_original_arc_buffers
    {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    {l r : ℝ} {G : GoodCut K} (cut : OriginalArcCut K E.a l r E.b G)
    (noHex : ¬HasTrefoilHexagon K) {late early : Set Space}
    (cl : IsCompact late) (ce : IsCompact early)
    (lateClear : Disjoint (AlignedCut.sweep (K.curve E.b) late) (originalArc K E.a l ∪ early))
    (earlyClear : Disjoint (AlignedCut.sweep (K.curve E.b) (originalArc K r E.b)) early)
    (J : Space ≃ₜ Space)
    (fixed : ∀ v ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 (edge (K.curve E.a) (K.curve E.b) v), J y=y)
    (inLate : J '' C.componentTrace E.b true ⊆ originalArc K r E.b ∪ late)
    (inEarly : J '' C.componentTrace E.b false ⊆ originalArc K E.a l ∪ early) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  obtain ⟨W,lo,hi,level⟩ := cut.sphere_of_buffers noHex cl ce lateClear earlyClear
  have pulled := DirectAligned.preserve_level level fixed
  exact crossing_of_source_return_sphere C fan aff (J.trans W) one_pos true
    (fun x hx => lo (J x) (inLate ⟨x,hx,rfl⟩))
    (fun x hx => hi (J x) (inEarly ⟨x,hx,rfl⟩)) pulled.unique pulled.regular

/-- The manuscript's one spectator-cone condition suffices after an actual
restoration of the smoothed traces. Essentiality belongs to the unchanged event. -/
theorem hexagon_of_restored_single_crossing
    {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    {G : GoodCut K} (cut : OriginalArcCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G)
    (spectators : Disjoint (AlignedCut.sweep (K.curve E.b)
      (originalArc K (E.D.cut C.i).2 E.b ∪
        triangleDisk C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2)))
      (earlierSpectatorChords C))
    (J : Space ≃ₜ Space)
    (fixed : ∀ v ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 (edge (K.curve E.a) (K.curve E.b) v), J y=y)
    (inEarly : J '' C.componentTrace E.b false ⊆ originalArc K E.a (E.D.cut C.i).1 ∪
      (originalEarlyCorner C ∪ earlierSpectatorChords C))
    (inLate : J '' C.componentTrace E.b true ⊆ originalArc K (E.D.cut C.i).2 E.b ∪ originalLateCorner C) :
    HasTrefoilHexagon K := by
  by_contra noHex
  obtain ⟨hv,hw,rv,rw,rv',rw'⟩ := C.central_fraction_bounds
  have hm : C.radius/C.w∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hw.1,(div_lt_one hw.1).mpr rw⟩
  have hn : C.radius/C.v∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hv.1,(div_lt_one hv.1).mpr rv⟩
  have hm' : C.radius/(1-C.w)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hw.2),(div_lt_one (sub_pos.mpr hw.2)).mpr rw'⟩
  have hn' : C.radius/(1-C.v)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hv.2),(div_lt_one (sub_pos.mpr hv.2)).mpr rv'⟩
  obtain ⟨lateClear,earlyClear⟩ := cut.buffers_of_spectator_clearance noHex hv hw rfl C.crossing
    hm hn hm' hn' spectators
  obtain ⟨ce,cl⟩ := compact_original_corners C
  exact Event.no_crossing_isotopy E
    (crossing_of_restored_original_arc_buffers C fan aff cut noHex cl
      (ce.union (compact_earlierSpectatorChords C)) lateClear earlyClear J fixed inLate inEarly)

private theorem joining_segment_in_capTriangle {P A B : Space} {α β : ℝ}
    (ap : 0<α) (bp : 0<β) :
    edge (edge P A α) (edge P B β) '' Icc (0:ℝ) 1 ⊆ capTriangle P A B α β := by
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨(1-u)*α,u*β,mul_nonneg (sub_nonneg.mpr hu.2) ap.le,mul_nonneg hu.1 bp.le,?_,?_⟩
  · simp [ap.ne',bp.ne']
  · unfold edge
    module

/-- A restoration fixing the return and the focus room fixes both complete
asymmetric corners, since their short joining segments lie in the chart cylinder. -/
theorem original_corners_fixed
    {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (room : C.box E.b '' cylinder ⊆ E.D.room C.i)
    (J : Space ≃ₜ Space)
    (returnFixed : ∀ x ∈ edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1, J x=x)
    (roomFixed : ∀ x ∈ E.D.room C.i, J x=x) :
    (∀ x ∈ originalEarlyCorner C, J x=x) ∧ (∀ x ∈ originalLateCorner C, J x=x) := by
  obtain ⟨hv,hw,rv,rw,rv',rw'⟩ := C.central_fraction_bounds
  have hm : C.radius/C.w∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hw.1,(div_lt_one hw.1).mpr rw⟩
  have hn : C.radius/C.v∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hv.1,(div_lt_one hv.1).mpr rv⟩
  have hm' : C.radius/(1-C.w)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hw.2),(div_lt_one (sub_pos.mpr hw.2)).mpr rw'⟩
  have hn' : C.radius/(1-C.v)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hv.2),(div_lt_one (sub_pos.mpr hv.2)).mpr rv'⟩
  obtain ⟨earlyCap,lateCap⟩ := C.central_cap_triangles_in_cylinder aff
  have fixCut : ∀ x ∈ cutEdge K (E.D.cut C.i), J x=x :=
    fun x hx => roomFixed x (E.D.localEdge C.i C.site hx)
  constructor
  · intro x hx
    change x∈asymmetricCorner _ _ _ _ _ '' Icc (-1:ℝ) 1 at hx
    rw [asymmetricCorner_trace hm hn] at hx
    rcases hx with (ret|cap)|src
    · rw [show C.crossingPoint=edge (K.curve E.a) (K.curve E.b) C.w from C.crossing,
        left_ray_image _ _ hw.1 rw.le] at ret
      exact returnFixed x ((image_mono (Icc_subset_Icc le_rfl (by linarith [hw.2,C.positive]))) ret)
    · exact roomFixed x (room (earlyCap (joining_segment_in_capTriangle hm.1 hn.1 cap)))
    · rw [MarkedCrossingChart.crossingPoint,left_ray_image _ _ hv.1 rv.le] at src
      exact fixCut x ((image_mono (Icc_subset_Icc le_rfl (by linarith [hv.2,C.positive]))) src)
  · intro x hx
    change x∈asymmetricCorner _ _ _ _ _ '' Icc (-1:ℝ) 1 at hx
    rw [asymmetricCorner_trace hm' hn'] at hx
    rcases hx with (ret|cap)|src
    · rw [show C.crossingPoint=edge (K.curve E.a) (K.curve E.b) C.w from C.crossing,
        right_ray_image _ _ (sub_pos.mpr hw.2) rw'.le] at ret
      exact returnFixed x ((image_mono (Icc_subset_Icc (by linarith [hw.1,C.positive]) le_rfl)) ret)
    · exact roomFixed x (room (lateCap (joining_segment_in_capTriangle hm'.1 hn'.1 cap)))
    · rw [MarkedCrossingChart.crossingPoint,right_ray_image _ _ (sub_pos.mpr hv.2) rv'.le] at src
      exact fixCut x ((image_mono (Icc_subset_Icc (by linarith [hv.1,C.positive]) le_rfl)) src)

/-- Endpoint data needed from the finite later-cut restoration. The return is
fixed on neighborhoods; the earlier edited source and focus room are fixed
pointwise; the late edited source is carried into the original late arc. -/
structure LaterChordRestoration {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) where
  map : Space ≃ₜ Space
  returnGerm : ∀ v ∈ Icc (0:ℝ) 1,
    ∀ᶠ y in 𝓝 (edge (K.curve E.a) (K.curve E.b) v), map y=y
  earlySource : ∀ x ∈ E.D.editedSource '' Icc E.a (E.D.cut C.i).1, map x=x
  focusRoom : ∀ x ∈ E.D.room C.i, map x=x
  lateSource : map '' (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b) ⊆
    originalArc K (E.D.cut C.i).2 E.b

/-- Restore later chords, use the original-arc cone argument, and pull the
resulting sphere back to the original essential crossing. -/
theorem hexagon_of_later_chord_restoration
    {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (room : C.box E.b '' cylinder ⊆ E.D.room C.i)
    {G : GoodCut K} (cut : OriginalArcCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G)
    (spectators : Disjoint (AlignedCut.sweep (K.curve E.b)
      (originalArc K (E.D.cut C.i).2 E.b ∪
        triangleDisk C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2)))
      (earlierSpectatorChords C))
    (restore : LaterChordRestoration C) : HasTrefoilHexagon K := by
  have returnFixed : ∀ x ∈ edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1,
      restore.map x=x := by
    rintro _ ⟨v,hv,rfl⟩
    exact (restore.returnGerm v hv).self_of_nhds
  obtain ⟨earlyCorner,lateCorner⟩ := original_corners_fixed C aff room restore.map
    returnFixed restore.focusRoom
  apply hexagon_of_restored_single_crossing E C fan aff cut spectators restore.map restore.returnGerm
  · rintro _ ⟨x,hx,rfl⟩
    rw [C.central_early_corner_trace aff] at hx
    rcases hx with source|corner
    · rw [restore.earlySource x source]
      rw [E.D.editedSource_early_image C.site] at source
      rcases source with ⟨s,hs,rfl⟩|chord
      · exact .inl ⟨s,hs.1,rfl⟩
      · exact .inr (.inr chord)
    · rw [earlyCorner x corner]
      exact .inr (.inl corner)
  · rintro _ ⟨x,hx,rfl⟩
    rw [C.central_late_corner_trace aff] at hx
    rcases hx with source|corner
    · exact .inl (restore.lateSource ⟨x,source,rfl⟩)
    · rw [lateCorner x corner]
      exact .inr corner

/-- Source traces after restoring every later chord and any selected earlier
chords. `spectators` is the trace of the earlier chords deliberately retained. -/
structure RestoredChordTraces {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) (spectators : Set Space) where
  map : Space ≃ₜ Space
  returnGerm : ∀ v ∈ Icc (0:ℝ) 1,
    ∀ᶠ y in 𝓝 (edge (K.curve E.a) (K.curve E.b) v), map y=y
  focusRoom : ∀ x ∈ E.D.room C.i, map x=x
  earlySource : map '' (E.D.editedSource '' Icc E.a (E.D.cut C.i).1) ⊆
    originalArc K E.a (E.D.cut C.i).1 ∪ spectators
  lateSource : map '' (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b) ⊆
    originalArc K (E.D.cut C.i).2 E.b

/-- Only the earlier chords deliberately retained after restoration need the
spectator-cone clearance. Original source arcs are handled by the cone theorem. -/
theorem hexagon_of_restored_source_traces
    {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (room : C.box E.b '' cylinder ⊆ E.D.room C.i)
    {G : GoodCut K} (cut : OriginalArcCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G)
    {spectators : Set Space} (compact : IsCompact spectators)
    (clear : Disjoint (AlignedCut.sweep (K.curve E.b)
      (originalArc K (E.D.cut C.i).2 E.b ∪
        triangleDisk C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2))) spectators)
    (restore : RestoredChordTraces C spectators) : HasTrefoilHexagon K := by
  by_contra noHex
  have returnFixed : ∀ x ∈ edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1,
      restore.map x=x := by
    rintro _ ⟨v,hv,rfl⟩
    exact (restore.returnGerm v hv).self_of_nhds
  obtain ⟨earlyCorner,lateCorner⟩ := original_corners_fixed C aff room restore.map
    returnFixed restore.focusRoom
  obtain ⟨hv,hw,rv,rw,rv',rw'⟩ := C.central_fraction_bounds
  have hm : C.radius/C.w∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hw.1,(div_lt_one hw.1).mpr rw⟩
  have hn : C.radius/C.v∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hv.1,(div_lt_one hv.1).mpr rv⟩
  have hm' : C.radius/(1-C.w)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hw.2),(div_lt_one (sub_pos.mpr hw.2)).mpr rw'⟩
  have hn' : C.radius/(1-C.v)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hv.2),(div_lt_one (sub_pos.mpr hv.2)).mpr rv'⟩
  obtain ⟨lateClear,earlyClear⟩ := cut.buffers_of_spectator_clearance noHex hv hw rfl C.crossing
    hm hn hm' hn' clear
  obtain ⟨ce,cl⟩ := compact_original_corners C
  apply Event.no_crossing_isotopy E
  apply crossing_of_restored_original_arc_buffers C fan aff cut noHex cl
    (ce.union compact) lateClear earlyClear restore.map restore.returnGerm
  · rintro _ ⟨x,hx,rfl⟩
    rw [C.central_late_corner_trace aff] at hx
    rcases hx with source|corner
    · exact .inl (restore.lateSource ⟨x,source,rfl⟩)
    · rw [lateCorner x corner]
      exact .inr corner
  · rintro _ ⟨x,hx,rfl⟩
    rw [C.central_early_corner_trace aff] at hx
    rcases hx with source|corner
    · rcases restore.earlySource ⟨x,source,rfl⟩ with original|spectator
      · exact .inl original
      · exact .inr (.inr spectator)
    · rw [earlyCorner x corner]
      exact .inr (.inl corner)

/-- One private graph cut can be restored while fixing all retained original
points, every point outside its private room, and a neighborhood of a prescribed
closed set disjoint from the interpolation track. -/
theorem restore_graph_cut_off_track
    {K : AnalyticKnot} {a b i : ℝ} {W : Set Space} {c : ℝ × ℝ}
    (g : Intrexagon.GraphCutData K a b i W c) (lr : c.1<c.2)
    {T : Set Space} (closed : IsClosed T)
    (clear : Disjoint (Cap.graphChordTrack K.curve g.height c.1 c.2) T) :
    ∃ J : Space ≃ₜ Space,
      (∀ s∈Icc a b, s∉Ioo c.1 c.2 → J (K.curve s)=K.curve s) ∧
      (∀ x∉W, J x=x) ∧ (∀ᶠ x in 𝓝ˢ T, J x=x) ∧
      J '' cutEdge K c=cutArc K c := by
  have cv : Continuous K.curve := (K.analytic.contDiff (n:=1)).continuous
  have compact : IsCompact (Cap.graphChordTrack K.curve g.height c.1 c.2) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold edge; fun_prop)
  obtain ⟨δ,dp,apart⟩ := clear.exists_cthickenings compact closed
  obtain ⟨H,ch,ih,start,fix,im,_⟩ := Cap.replace_graph_marked_off_track
    K.curve cv lr g.height g.increasing (K.curve i) g.radius g.positive g.near
    isClosed_cthickening (apart.mono_left (self_subset_cthickening _))
  let J := (H 1).symm
  have inverseFixed (x : Space)
      (safe : (2*g.radius ≤ dist x (K.curve i) ∨ g.height x ≤ g.height (K.curve c.1) ∨
        g.height (K.curve c.2) ≤ g.height x) ∨ x∈cthickening δ T) : J x=x := by
    apply (H 1).injective
    simpa only [J,Homeomorph.apply_symm_apply] using (fix 1 x safe).symm
  refine ⟨J,?_,?_,?_,?_⟩
  · intro s hs notCut
    exact inverseFixed _ (.inl (g.retained s hs notCut))
  · intro x out
    exact inverseFixed _ (.inl (.inl (le_of_not_gt (fun near => out (g.support near)))))
  · exact Intrexagon.FiniteRestoration.fixed_near_of_cthickening dp
      (fun x hx => inverseFixed x (.inr hx))
  · change (H 1).symm '' (edge (K.curve c.1) (K.curve c.2) '' Icc (0:ℝ) 1)=_
    rw [←im,image_image]
    simp [cutArc]

/-- The whole straight graph interpolation stays in the recorded private room. -/
theorem graph_cut_track_subset_room
    {K : AnalyticKnot} {a b i : ℝ} {W : Set Space} {c : ℝ × ℝ}
    (g : Intrexagon.GraphCutData K a b i W c) (lr : c.1≤c.2) :
    Cap.graphChordTrack K.curve g.height c.1 c.2 ⊆ W := by
  apply (track_in_ball K g.height lr g.increasing ?_).trans g.support
  rintro _ ⟨s,hs,rfl⟩
  apply mem_ball.mpr
  exact (mem_closedBall.mp (g.near s hs)).trans_lt (by linarith [g.positive])

/-- For a later cut, source-ordered separation of the private room from the
return supplies the complete relative restoration automatically. -/
theorem restore_graph_cut_off_room
    {K : AnalyticKnot} {a b i : ℝ} {W : Set Space} {c : ℝ × ℝ}
    (g : Intrexagon.GraphCutData K a b i W c) (lr : c.1<c.2)
    {T : Set Space} (closed : IsClosed T) (clear : Disjoint W T) :
    ∃ J : Space ≃ₜ Space,
      (∀ s∈Icc a b, s∉Ioo c.1 c.2 → J (K.curve s)=K.curve s) ∧
      (∀ x∉W, J x=x) ∧ (∀ᶠ x in 𝓝ˢ T, J x=x) ∧
      J '' cutEdge K c=cutArc K c :=
  restore_graph_cut_off_track g lr closed (clear.mono_left (graph_cut_track_subset_room g lr.le))

end
end Trefoil.OneHole.Extraction
