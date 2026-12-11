import TrexagonCompat
import TrexagonProofBlocks
import Trefoil.ClassifiedPhysicalCube
import RegressionEndpointGeometry
import RegularDevelopableAffine
import FocusCasesGerms
import FocusCasesEventLabels
import FocusCasesPhysicalTransfer
import FocusPhysicalCentralCaps

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9 Cone
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {a t i ε : ℝ}

theorem stationary_regular_samples (selected : Selected K a t i) {η : ℝ} (positive : 0 < η) :
    ∃ E : Event K, LocalizedLoss K a t i η E ∧
      E.L ∈ Ioo (t-η) t ∧ E.R ∈ Ioo t (t+η) ∧
      ¬contact K a E.L ∧ ¬contact K a E.R ∧
      IsUnknot (shortcut K a E.L) ∧ ¬IsUnknot (shortcut K a E.R) ∧
      AmbientIsotopic (shortcut K a E.L) (E.D.family E.L) ∧
      AmbientIsotopic (shortcut K a E.R) (E.D.family E.R) := by
  obtain ⟨E, loss⟩ := selected.loss η positive
  obtain ⟨lo, left, right, hi⟩ := loss.bracket
  have before := loss.before E.L ⟨le_rfl, left⟩
  have after := loss.after E.R ⟨right, le_rfl⟩
  have l := E.D.left
  have r := E.D.right
  change AmbientIsotopic (shortcut K E.a E.L) (E.D.family E.L) at l
  change AmbientIsotopic (shortcut K E.a E.R) (E.D.family E.R) at r
  exact ⟨E,loss,⟨lo,left⟩,⟨right,hi⟩,before.1,after.1,before.2,after.2,
    by simpa only [←loss.anchor] using! l, by simpa only [←loss.anchor] using! r⟩

theorem focus_coordinate_iff (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    {s x : ℝ} (inside : s ∈ Ioo a (a+1))
    (hit : K.curve s = edge (K.curve a) (K.curve t) x) :
    x = G.z ↔ s = G.u := by
  constructor
  · intro same
    have equal : K.curve s = K.curve G.u := by rw [hit,G.onLine,same]
    rcases lt_trichotomy s G.u with h | h | h
    · exact ((curve_distinct_short K h (by linarith [inside.1,G.inTurn.2])) equal.symm).elim
    · exact h
    · exact ((curve_distinct_short K h (by linarith [inside.2,G.inTurn.1])) equal).elim
  · intro same
    have eq : edge (K.curve a) (K.curve t) x = edge (K.curve a) (K.curve t) G.z := by
      rw [←hit,←G.onLine,same]
    have zero : (x-G.z) • (K.curve t-K.curve a) = 0 := by
      calc
        _ = edge (K.curve a) (K.curve t) x - edge (K.curve a) (K.curve t) G.z := by
          unfold edge
          module
        _ = 0 := sub_eq_zero.mpr eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr D.distinct))

structure ChordFocusModel (K : AnalyticKnot) (a t u p : ℝ) where
  frame : Space ≃ᵃ[ℝ] Space
  line : ∀ x, frame (edge (K.curve a) (K.curve t) x) = toSpace (x,0,0)
  anchor : Cone.LateralHit (affineKnot K frame) a 0 p
  focus : FocusCases.FocalHit (affineKnot K frame) u p
  lateral : ∀ s x, K.curve s = edge (K.curve a) (K.curve t) x → x ≠ p →
    Nonempty (Cone.LateralHit (affineKnot K frame) s x p)

theorem chord_focus_model (D : ContactRuling K a t) (G : RegressionHit D.tracking) :
    Nonempty (ChordFocusModel K a t G.u G.z) := by
  let b := -G.c a/G.z
  have bn : b ≠ 0 := div_ne_zero (neg_ne_zero.mpr G.nonzero) G.offAnchor
  let F := G.sourceFrame.trans (longitudinalFrame b bn)
  have comp : affineKnot G.normalKnot (longitudinalFrame b bn) = affineKnot K F :=
    affineKnot_trans K G.sourceFrame (longitudinalFrame b bn)
  have coord (x : ℝ) : -G.c a*x/G.z/b=x := by
    dsimp [b]
    field_simp [G.nonzero,G.offAnchor] <;> ring
  have focusCoord : -G.c a/b=G.z := by
    dsimp [b]
    field_simp [G.nonzero,G.offAnchor]
  obtain ⟨⟨focus⟩,⟨anchor⟩,ordinary⟩ := G.classified_source_germs D
  refine ⟨⟨F,?_,?_,?_,?_⟩⟩
  · intro x
    change longitudinalFrame b bn (G.sourceFrame _) = _
    rw [G.normal_return_point,longitudinalFrame_axis,coord]
  · simpa only [comp,zero_div,focusCoord] using! anchor.longitudinal_normalized b bn
  · simpa only [comp,focusCoord] using! focus.longitudinal_normalized b bn
  · intro s x point different
    obtain ⟨germ⟩ := ordinary s x point different
    exact ⟨by simpa only [comp,coord,focusCoord] using! germ.longitudinal_normalized b bn⟩

private theorem original_axis_hit {u p s x : ℝ} (M : ChordFocusModel K a t u p)
    (hit : (affineKnot K M.frame).curve s = toSpace (x,0,0)) :
    K.curve s = edge (K.curve a) (K.curve t) x :=
  M.frame.injective (hit.trans (M.line x).symm)

theorem focus_terminal_or_retained (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (M : ChordFocusModel K a t G.u G.z) (selected : Selected K a t i) :
    G.u = t ∨ G.u ∈ physicalSites K a t := by
  by_contra missing
  push_neg at missing
  let J := affineKnot K M.frame
  have turn := selected.loss.in_source_turn
  have endHit : K.curve t = edge (K.curve a) (K.curve t) 1 := by simp [edge]
  have terminal : (1:ℝ) ≠ G.z :=
    fun equal => missing.1 ((focus_coordinate_iff D G turn endHit).mp equal).symm
  obtain ⟨endGerm⟩ := M.lateral t 1 endHit terminal
  have different {s x : ℝ} (time : s ∈ Ioo a t) (hx : x ∈ Ioo (0:ℝ) 1)
      (hit : K.curve s = edge (K.curve a) (K.curve t) x) : x ≠ G.z := by
    intro same
    have eq := (focus_coordinate_iff D G ⟨time.1,time.2.trans turn.2⟩ hit).mp same
    exact missing.2 (eq ▸ (show s ∈ physicalSites K a t from ⟨time,x,hx,hit⟩))
  have level (x : ℝ) : Cone.curvatureLevel G.z (-1) 2 x = G.z := by
    unfold Cone.curvatureLevel
    ring
  have regular : Cone.RegularDevelopableGeometry J a t G.z (-1) 2 := {
    anchor := by
      change M.frame (K.curve a) = 0
      calc
        _ = toSpace (0,0,0) := by simpa [edge] using! M.line 0
        _ = 0 := by
          ext j
          fin_cases j <;> simp [Cone.toSpace,Matrix.cons_val_two]
    curvature_nonzero := by norm_num
    anchor_nonfocal := G.offAnchor
    terminal_nonfocal := by intro eq; apply terminal; linarith
    terminal := by rw [level]; exact endGerm
    ordinary := by
      intro s hs x hx point
      have hit := original_axis_hit M point
      rw [level]
      exact M.lateral s x hit (different hs hx hit)
    retained_nonfocal := by
      rintro s ⟨time,x,hx,hit⟩
      have axisAt : J.curve s = toSpace (x,0,0) :=
        hit.trans ((edge_affine_frame M.frame _ _ x).trans (M.line x))
      have coordinate : J.curve s 0 = x := by rw [axisAt]; rfl
      have ne := different time hx (original_axis_hit M axisAt)
      rw [coordinate]
      intro eq
      apply ne
      linarith }
  obtain ⟨δ,dp,compare⟩ := regular.shortcuts_ambient_original M.frame selected.anchor turn selected.exposed
  obtain ⟨E,_,left,right,_,_,unknot,knotted,_,_⟩ := stationary_regular_samples selected dp
  exact knotted ((compare E.L left E.R right).symm.trans unknot)

theorem favorable_source_sides {u p : ℝ} (M : ChordFocusModel K a t u p)
    (source : u ∈ Ioo a t) (favorable : 0 < M.focus.vertical 0) :
    ∃ r > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) r,
      a < u-h ∧ u-h < u ∧ u < u+h ∧ u+h < t ∧
      (affineKnot K M.frame).curve (u-h) 2 < 0 ∧
      0 < (affineKnot K M.frame).curve (u+h) 2 := by
  have positive : ∀ᶠ h : ℝ in 𝓝 0, 0 < M.focus.vertical h :=
    M.focus.vert_cont.eventually (Ioi_mem_nhds favorable)
  obtain ⟨δ,dp,around⟩ := Metric.eventually_nhds_iff.mp (M.focus.germ.and positive)
  refine ⟨min δ (min (u-a) (t-u)),lt_min dp (lt_min (sub_pos.mpr source.1) (sub_pos.mpr source.2)),?_⟩
  intro h hh
  obtain ⟨hd,ha,ht⟩ := (lt_min_iff.mp hh.2).imp id lt_min_iff.mp
  have hpos := hh.1
  have plus := around (show dist h 0 < δ by simpa [Real.dist_eq,abs_of_pos hpos] using! hd)
  have minus := around (show dist (-h) 0 < δ by simpa [Real.dist_eq,abs_of_pos hpos] using! hd)
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · rw [sub_eq_add_neg,minus.1.2]
    exact mul_neg_of_neg_of_pos (by nlinarith [pow_pos hpos 3] : (-h)^3 < 0) minus.2
  · rw [plus.1.2]
    exact mul_pos (pow_pos hpos 3) plus.2

noncomputable def SameSideFocusOrder (K : AnalyticKnot) (a t u p : ℝ) : Prop :=
  ∀ s r x y, s ∈ Ioo a t → r ∈ Ioo a t → s < r →
    x ∈ Ioo (0:ℝ) 1 → y ∈ Ioo (0:ℝ) 1 →
    K.curve s = edge (K.curve a) (K.curve t) x →
    K.curve r = edge (K.curve a) (K.curve t) y →
    ((r < u ∧ x < p ∧ y < p) ∨ (u < s ∧ p < x ∧ p < y)) → x < y

theorem same_side_focus_order {u p : ℝ} (M : ChordFocusModel K a t u p)
    (turn : t < a+1) (time : u ∈ Ioo a t) (longitude : p ∈ Ioo (0:ℝ) 1)
    (noHex : ¬HasTrefoilHexagon K) : SameSideFocusOrder K a t u p := by
  intro s r x y hs hr sr hx hy hitS hitR side
  by_contra bad
  have diff : x ≠ y := by
    intro eq
    exact (curve_distinct_short K sr (by linarith [hs.1,hr.2]))
      (by rw [hitS,hitR,eq])
  have invert := lt_of_le_of_ne (le_of_not_gt bad) diff.symm
  apply noHex
  apply (hasTrefoilHexagon_affine_iff K M.frame).mp
  rcases side with ⟨ru,xp,yp⟩ | ⟨us,px,py⟩
  · obtain ⟨C⟩ := M.lateral s x hitS xp.ne
    obtain ⟨B⟩ := M.lateral r y hitR yp.ne
    exact FocusCases.focal_endpoint_inversion hy.1 invert xp hs.1 sr ru (time.2.trans turn)
      M.anchor C B M.focus
  · obtain ⟨C⟩ := M.lateral s x hitS px.ne'
    obtain ⟨B⟩ := M.lateral r y hitR py.ne'
    obtain ⟨endGerm⟩ := M.lateral t 1 (by simp [edge]) longitude.2.ne'
    exact FocusCases.focal_initial_endpoint_inversion py invert hx.2 us sr hr.2
      (by linarith [time.1]) M.focus C B endGerm

noncomputable def OriginalFocusOrder (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (M : ChordFocusModel K a t G.u G.z) : Prop :=
  (M.focus.reversed 1).vertical 0 = M.focus.vertical 0 ∧
  (∃ direction r : ℝ, (direction=1 ∨ direction= -1) ∧ 0<r ∧
    StrictMonoOn (fun s => direction * (affineKnot K M.frame).curve s 0) (Icc (G.u-r) (G.u+r))) ∧
      ((G.u = t ∧ Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t)) ∨
        (G.u ∈ physicalSites K a t ∧ G.z ∈ Ioo (0:ℝ) 1 ∧
          SameSideFocusOrder K a t G.u G.z ∧
          ((0 < M.focus.vertical 0 ∧ ∃ r > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) r,
            a < G.u-h ∧ G.u-h < G.u ∧ G.u < G.u+h ∧ G.u+h < t ∧
            (affineKnot K M.frame).curve (G.u-h) 2 < 0 ∧
            0 < (affineKnot K M.frame).curve (G.u+h) 2) ∨
          (M.focus.vertical 0 < 0 ∧ Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t)))))

theorem classified_focus_order (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (selected : Selected K a t i) (noHex : ¬HasTrefoilHexagon K) :
    ∃ M : ChordFocusModel K a t G.u G.z, OriginalFocusOrder D G M := by
  obtain ⟨M⟩ := chord_focus_model D G
  have turn := selected.loss.in_source_turn
  refine ⟨M,M.focus.reversed_vertical 1,M.focus.longitudinal_window,?_⟩
  rcases focus_terminal_or_retained D G M selected with terminal | retained
  · exact Or.inl ⟨terminal,G.endpoint_alignment_original D terminal selected.anchor turn noHex⟩
  obtain ⟨time,x,hx,hit⟩ := retained
  have coord := (focus_coordinate_iff D G ⟨time.1,time.2.trans turn.2⟩ hit).mpr rfl
  have longitude : G.z ∈ Ioo (0:ℝ) 1 := coord ▸ hx
  refine Or.inr ⟨⟨time,G.z,longitude,G.onLine⟩,longitude,same_side_focus_order M turn.2 time longitude noHex,?_⟩
  rcases lt_or_gt_of_ne M.focus.exits with adverse | favorable
  · have endHit : K.curve t = edge (K.curve a) (K.curve t) 1 := by simp [edge]
    obtain ⟨endGerm⟩ := M.lateral t 1 endHit longitude.2.ne'
    let interior : FocusCases.FocalInteriorGeometry (affineKnot K M.frame) a t G.u := {
      endLevel := 1
      apexLevel := G.z
      apex_inside := longitude
      apex_time := time
      anchor := M.anchor
      terminal := endGerm
      apex := M.focus
      adverse := adverse
      ordinary := fun s x _ _ different point => M.lateral s x (original_axis_hit M point) different }
    exact Or.inr ⟨adverse,interior.aligned_original selected.anchor turn noHex⟩
  · exact Or.inl ⟨favorable,favorable_source_sides M time favorable⟩

structure EventFocusLabels (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) : Prop where
  chartSite : C.i = i
  crossingTime : E.b ≠ t
  sourceMarks : PhysicalWall.eventMarks E C.i = ((a,(E.D.cut i).1),((E.D.cut i).2,E.b))
  terminal : G.u = t ↔ G.z = 1
  position : (G.u = t ∧ Nonempty (FocusCases.FocalEndpointGeometry G.unitKnot a t)) ∨
    (G.u = C.i ∧ G.z ∈ Ioo (0:ℝ) 1) ∨
    (G.u ∈ E.D.sites ∧ G.u ≠ C.i ∧ G.z ∈ Ioo (0:ℝ) 1)
  focus : Nonempty (FocusCases.FocalHit G.normalKnot G.u (-G.c a))
  sites : ∀ j ∈ E.D.sites, ∃ x ∈ Ioo (0:ℝ) 1,
    K.curve j = edge (K.curve a) (K.curve t) x ∧
    (x = G.z ↔ j = G.u) ∧
    (j ≠ G.u → Nonempty (Cone.LateralHit G.normalKnot j (-G.c a*x/G.z) (-G.c a)))

theorem event_focus_labels (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (selected : Selected K a t i) {E : Event K} (loss : LocalizedLoss K a t i ε E)
    (C : MarkedCrossingChart E.toCrossingWindow) : EventFocusLabels D G E C i := by
  have turn := selected.loss.in_source_turn
  have endHit : K.curve t = edge (K.curve a) (K.curve t) 1 := by simp [edge]
  have terminal := focus_coordinate_iff D G turn endHit
  obtain ⟨focal,_,ordinary⟩ := G.classified_source_germs D
  have sites (j : ℝ) (hj : j ∈ E.D.sites) := (loss.sites j).mp hj
  have anchor : E.a = a := loss.anchor
  have labels (j : ℝ) (hj : j ∈ E.D.sites) :
      ∃ x ∈ Ioo (0:ℝ) 1, K.curve j = edge (K.curve a) (K.curve t) x ∧
        (x = G.z ↔ j = G.u) ∧
        (j ≠ G.u → Nonempty (Cone.LateralHit G.normalKnot j (-G.c a*x/G.z) (-G.c a))) := by
    obtain ⟨time,x,hx,hit⟩ := sites j hj
    have exactly := focus_coordinate_iff D G ⟨time.1,time.2.trans turn.2⟩ hit
    exact ⟨x,hx,hit,exactly,fun h => ordinary j x hit (fun eq => h (exactly.mp eq))⟩
  refine ⟨C.active_site_eq loss,loss.regular.1,?_,?_,?_,focal,labels⟩
  · simp only [PhysicalWall.eventMarks,C.active_site_eq loss,anchor]
  · exact ⟨fun eq => (terminal.mpr eq.symm).symm,fun eq => (terminal.mp eq.symm).symm⟩
  · by_cases last : G.u = t
    · exact Or.inl ⟨last,G.endpoint_geometry D last⟩
    obtain ⟨M⟩ := chord_focus_model D G
    have retained := (loss.sites G.u).mpr ((focus_terminal_or_retained D G M selected).resolve_left last)
    obtain ⟨x,hx,_,iff,_⟩ := labels G.u retained
    have interior : G.z ∈ Ioo (0:ℝ) 1 := (iff.mpr rfl) ▸ hx
    by_cases active : G.u = C.i
    · exact Or.inr (Or.inl ⟨active,interior⟩)
    · exact Or.inr (Or.inr ⟨retained,active,interior⟩)

noncomputable def spectatorProtection (E : Event K) (i : ℝ) : Set Space :=
  ⋃ j ∈ E.D.sites.erase i, closure (E.D.room j)

theorem spectatorProtection_closed (E : Event K) (i : ℝ) :
    IsClosed (spectatorProtection E i) :=
  isClosed_biUnion_finset (fun _ _ => isClosed_closure)

theorem spectatorRoom_subset (E : Event K) {j i : ℝ} (site : j ∈ E.D.sites) (other : j ≠ i) :
    E.D.room j ⊆ spectatorProtection E i := by
  intro x hx
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨other,site⟩,subset_closure hx⟩

theorem spectatorProtection_least (E : Event K) (i : ℝ) {T : Set Space} (closed : IsClosed T)
    (rooms : ∀ j ∈ E.D.sites, j ≠ i → E.D.room j ⊆ T) : spectatorProtection E i ⊆ T := by
  intro x hx
  obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp hx
  obtain ⟨other,site⟩ := Finset.mem_erase.mp hj
  exact closure_minimal (rooms j site other) closed mem

theorem spectatorProtection_compact {E : Event K} (loss : LocalizedLoss K a t i ε E) :
    IsCompact (spectatorProtection E i) := by
  apply Finset.isCompact_biUnion
  intro j _
  exact (isCompact_closedBall (K.curve j) ε).of_isClosed_subset isClosed_closure
    (closure_minimal ((loss.support j).trans ball_subset_closedBall) isClosed_closedBall)

theorem activeRoom_disjoint_protection (E : Event K) {i : ℝ} (active : i ∈ E.D.sites) :
    Disjoint (E.D.room i) (spectatorProtection E i) := by
  apply Set.disjoint_left.mpr
  intro x inside protectedPoint
  obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp protectedPoint
  obtain ⟨different,site⟩ := Finset.mem_erase.mp hj
  exact Set.disjoint_left.mp ((E.D.apart active site different.symm).closure_right
    (E.D.openRoom i)) inside mem

theorem protected_chords_iff (E : Event K) (i : ℝ) (early late : Set Space) :
    (∃ T : Set Space, IsClosed T ∧ (∀ j ∈ E.D.sites, j ≠ i → E.D.room j ⊆ T) ∧
      Disjoint early T ∧ Disjoint late T) ↔
    Disjoint early (spectatorProtection E i) ∧ Disjoint late (spectatorProtection E i) := by
  constructor
  · rintro ⟨T,closed,rooms,left,right⟩
    have minimal := spectatorProtection_least E i closed rooms
    exact ⟨left.mono_right minimal,right.mono_right minimal⟩
  · rintro ⟨left,right⟩
    exact ⟨_,spectatorProtection_closed E i,fun _ hj h => spectatorRoom_subset E hj h,left,right⟩

structure MovingEventInputs (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow) (i : ℝ) : Prop where
  labels : EventFocusLabels D G E C i
  compact : IsCompact (spectatorProtection E i)
  rooms : ∀ j ∈ E.D.sites, j ≠ C.i → E.D.room j ⊆ spectatorProtection E i
  activeClear : Disjoint (E.D.room C.i) (spectatorProtection E i)
  caps : ∀ (e : Bool) (u : Time), C.endCap E.b (MarkedCrossingChart.face e) u =
    edge (E.D.editedSource (C.sourceFoot E.b e))
      (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u : ℝ)

theorem classified_moving_events (selected : Selected K a t i) (facts : Facts .movingFocus K a t i) :
    ∃ (D : ContactRuling K a t) (G : RegressionHit D.tracking),
      rulingDet K D.tracking.endpoint a = 0 ∧
      ∀ (δ : ℝ) (E : Event K), LocalizedLoss K a t i δ E →
        ∃ C : MarkedCrossingChart E.toCrossingWindow, MovingEventInputs D G E C i := by
  obtain ⟨D,rank,⟨G⟩⟩ := movingFocus_data facts
  refine ⟨D,G,rank,?_⟩
  intro δ E loss
  have anchor : E.a = a := loss.anchor
  have exposed : Exposed K E.a := by
    rw [anchor]
    exact selected.exposed
  obtain ⟨C,caps⟩ := exposed_event_straight_caps E exposed
  have label := C.active_site_eq loss
  exact ⟨C,event_focus_labels D G selected loss C,spectatorProtection_compact loss,
    fun j hj diff => spectatorRoom_subset E hj (by simpa only [label] using! diff),
    by simpa only [label] using! activeRoom_disjoint_protection E loss.active.1, caps⟩

theorem moving_focus_order_and_events (selected : Selected K a t i) (facts : Facts .movingFocus K a t i)
    (noHex : ¬HasTrefoilHexagon K) :
    ∃ (D : ContactRuling K a t) (G : RegressionHit D.tracking)
      (M : ChordFocusModel K a t G.u G.z), OriginalFocusOrder D G M ∧
      rulingDet K D.tracking.endpoint a = 0 ∧
      ∀ (δ : ℝ) (E : Event K), LocalizedLoss K a t i δ E →
        ∃ C : MarkedCrossingChart E.toCrossingWindow, MovingEventInputs D G E C i := by
  obtain ⟨D,G,rank,events⟩ := classified_moving_events selected facts
  obtain ⟨model,order⟩ := classified_focus_order D G selected noHex
  exact ⟨D,G,model,order,rank,events⟩

theorem MovingEventInputs.central_split {D : ContactRuling K a t} {G : RegressionHit D.tracking}
    {E : Event K} {C : MarkedCrossingChart E.toCrossingWindow} (inputs : MovingEventInputs D G E C i)
    (np : ¬LiesInPlane K)
    (leftSimple : simpleClosure K E.a (E.D.cut C.i).1)
    (rightSimple : simpleClosure K (E.D.cut C.i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b))
    (leftClear : Disjoint (edge (K.curve E.a) (K.curve (E.D.cut C.i).1) '' Icc 0 1)
      (spectatorProtection E i))
    (rightClear : Disjoint (edge (K.curve (E.D.cut C.i).2) (K.curve E.b) '' Icc 0 1)
      (spectatorProtection E i))
    (frequent : ∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
      (∃ cut : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 cut) ∧
        PhysicalWall.EverySpectatorEditSplits K C.i E z)
    (clear : ∀ u∈Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
        C.centralEditedExterior) :
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) :=
  C.central_physical_split_from_frequent_good_cuts np leftSimple rightSimple apart
    inputs.compact.isClosed leftClear rightClear inputs.rooms frequent inputs.caps clear

end
end Trefoil.OneHole.Extraction.ProofBlocks
