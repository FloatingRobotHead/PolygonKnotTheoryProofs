import TrexagonCompat
import Trefoil.MovingFocusEventComparison

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ} {E : Event K}

noncomputable def CapStripClear (C : MarkedCrossingChart E.toCrossingWindow) : Prop :=
  ∀ u ∈ Ioo C.centralUpperFraction 1,
    let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
    Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
      movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
      C.centralEditedExterior

structure LabelledCapMotion (C : MarkedCrossingChart E.toCrossingWindow) (u : ℝ)
    (H : Time → Space ≃ₜ Space) : Prop where
  continuous : Continuous (fun z : Time × Space => H z.1 z.2)
  inverseContinuous : Continuous (fun z : Time × Space => (H z.1).symm z.2)
  start : ∀ x, H 0 x = x
  exterior : ∀ s x, x ∈ C.centralEditedExterior → H s x = x
  attachments : ∀ s x, x ∈ ({K.curve E.a, K.curve E.b,
    K.curve (E.D.cut C.i).1, K.curve (E.D.cut C.i).2} : Set Space) → H s x = x
  labels : ∀ e, H 1 '' C.componentTrace E.b e = C.centralBalancedTrace u e

structure LabelledSmoothingSlice (C : MarkedCrossingChart E.toCrossingWindow)
    (W : Space ≃ₜ Space) (r s : ℝ) : Prop where
  embeds : ∀ e, Topology.IsEmbedding (C.smoothingCircle s e)
  disjoint : Disjoint (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true))
  lateInside : MapsTo W (range (C.smoothingCircle s true)) (ball 0 r)
  earlyOutside : MapsTo W (range (C.smoothingCircle s false)) (closedBall 0 r)ᶜ
  surgery : s ≠ E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
    range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)

theorem labelled_smoothing_interval (C : MarkedCrossingChart E.toCrossingWindow)
    (W : Space ≃ₜ Space) {r : ℝ}
    (inside : MapsTo W (C.componentTrace E.b true) (ball 0 r))
    (outside : MapsTo W (C.componentTrace E.b false) (closedBall 0 r)ᶜ) :
    ∃ h > 0, E.p ≤ E.b-h ∧ E.b+h ≤ E.q ∧
      ∀ s ∈ Ioo (E.b-h) (E.b+h), LabelledSmoothingSlice C W r s := by
  have near : ∀ᶠ s in 𝓝 E.b, LabelledSmoothingSlice C W r s := by
    filter_upwards [C.fixed_sphere_near_event_label true W r inside outside,
      C.smoothingCircles_trace] with s safe trace
    have early := (trace.1 false).2
    have late := (trace.1 true).2
    refine ⟨fun e => (trace.1 e).1,?_,?_,?_,?_⟩
    · exact trace.2
    · simpa only [late] using! safe.1
    · simpa only [early] using! safe.2.1
    · intro diff
      simpa only [early,late] using! safe.2.2 diff
  obtain ⟨d,dp,all⟩ := Metric.eventually_nhds_iff.mp near
  let h := min d (min (E.b-E.p) (E.q-E.b))
  have hp : 0 < h := lt_min dp (lt_min (sub_pos.mpr E.times.2.2.1) (sub_pos.mpr E.times.2.2.2.1))
  have hd : h ≤ d := min_le_left ..
  have hl : h ≤ E.b-E.p := (min_le_right ..).trans (min_le_left ..)
  have hr : h ≤ E.q-E.b := (min_le_right ..).trans (min_le_right ..)
  refine ⟨h,hp,by linarith,by linarith,?_⟩
  intro s hs
  apply all
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hs.1,hs.2]

theorem MovingEventInputs.common_cap_motion_and_smoothing {D : ContactRuling K a t}
    {G : RegressionHit D.tracking} {C : MarkedCrossingChart E.toCrossingWindow}
    (inputs : MovingEventInputs D G E C i) (base : ProtectedEventClosures C i)
    (frequent : ∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E C.i),
      (∃ cut : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 cut) ∧
        PhysicalWall.EverySpectatorEditSplits K C.i E z) (clear : CapStripClear C) :
    ∃ u ∈ Ioo C.centralUpperFraction 1, ∃ H : Time → Space ≃ₜ Space,
      LabelledCapMotion C u H ∧ ∃ Q : Space ≃ₜ Space, ∃ r > 0,
        MapsTo Q (C.centralBalancedTrace u true) (ball 0 r) ∧
        MapsTo Q (C.centralBalancedTrace u false) (closedBall 0 r)ᶜ ∧
        MapsTo ((H 1).trans Q) (C.componentTrace E.b true) (ball 0 r) ∧
        MapsTo ((H 1).trans Q) (C.componentTrace E.b false) (closedBall 0 r)ᶜ ∧
        ∃ h > 0, E.p ≤ E.b-h ∧ E.b+h ≤ E.q ∧ ∀ s ∈ Ioo (E.b-h) (E.b+h),
          LabelledSmoothingSlice C ((H 1).trans Q) r s := by
  have fixed := (inputs.frequent_private_splits_iff_fixed base).mp frequent
  have edited := fixed (E.D.laterSites C.i) (E.D.earlierSites C.i)
    (fun _ hj => Finset.mem_filter.mp hj) (fun _ hj => Finset.mem_filter.mp hj)
  have privateSplit : SphereSeparated (C.centralPrivateTrace true) (C.centralPrivateTrace false) := by
    rwa [C.centralPrivateTrace_late_eq_multiShortcut,C.centralPrivateTrace_early_eq_multiShortcut]
  have above : ∀ᶠ u in 𝓝[<] (1:ℝ), C.centralUpperFraction < u :=
    (eventually_gt_nhds C.central_fraction_interval.2.2).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ u in 𝓝[<] (1:ℝ), u < 1 := self_mem_nhdsWithin
  have near := (C.central_private_split_near_terminal_label true privateSplit).filter_mono
    (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  obtain ⟨u,⟨lower,upper⟩,Q,r,rp,inside,outside⟩ := ((above.and below).and near).exists
  obtain ⟨H,cont,inv,start,fixes,att,images⟩ := C.central_smoothing_to_balanced inputs.caps lower.le
    C.centralEditedExterior_isCompact.isClosed (Subset.refl _) (clear u ⟨lower,upper⟩)
  have left : MapsTo ((H 1).trans Q) (C.componentTrace E.b true) (ball 0 r) :=
    fun _ hx => inside ((images true) ▸ mem_image_of_mem (H 1) hx)
  have right : MapsTo ((H 1).trans Q) (C.componentTrace E.b false) (closedBall 0 r)ᶜ :=
    fun _ hx => outside ((images false) ▸ mem_image_of_mem (H 1) hx)
  exact ⟨u,⟨lower,upper⟩,H,⟨cont,inv,start,fixes,att,images⟩,Q,r,rp,inside,outside,left,right,
    labelled_smoothing_interval C _ left right⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
