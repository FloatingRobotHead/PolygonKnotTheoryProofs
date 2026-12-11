import TrexagonCompat
import Trefoil.SelectedSpectatorSlices
import Trefoil.MovingFocusSection

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Tangle CylinderGluing OneHole OneHole.Extraction SpectatorEdit
open OneHole.Extraction.ProofBlocks
open scoped Topology
open private nonzero_of_model from Trefoil.IsolatedBandSphere
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)

noncomputable def MarkedPrivatePair {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (s : ℝ) (first : Bool) : Prop :=
  ∃ (z : Marks) (G : GoodCut K) (H : Space ≃ₜ Space),
    PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
    H '' closedArc K z.1.1 z.1.2=range (C.smoothingCircle s first) ∧
    H '' closedArc K z.2.1 z.2.2=range (C.smoothingCircle s (!first))

theorem MarkedPrivatePair.split {E : Event K} {C : MarkedCrossingChart E.toCrossingWindow}
    {s : ℝ} {first : Bool} (labels : MarkedPrivatePair C s first) (nh : ¬HasTrefoilHexagon K) :
    SphereSeparated (range (C.smoothingCircle s first)) (range (C.smoothingCircle s (!first))) := by
  obtain ⟨_,_,H,cut,early,late⟩ := labels
  obtain ⟨W,r,rp,ins,out⟩ := private_loops_split_of_no_trexagon cut nh
  rw [←early,←late]
  refine ⟨H.symm.trans W,r,rp,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [Homeomorph.trans_apply,H.symm_apply_apply] using! ins hx
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [Homeomorph.trans_apply,H.symm_apply_apply] using! out hx

private theorem compare_in_loss_window {E : Event K} {C : MarkedCrossingChart E.toCrossingWindow}
    {first : Bool} (fan : Slide.SourceFan K E.a E.b)
    (B : OrdinarySplitComparison E.toCrossingWindow)
    (labels : MarkedPrivatePair C E.b first) (nh : ¬HasTrefoilHexagon K) : False := by
  obtain ⟨h,hp,agree⟩ := B C fan first (labels.split nh)
  have left : Ioo (E.b-h) E.b∈𝓝[<] E.b := Ioo_mem_nhdsLT (sub_lt_self _ hp)
  have right : Ioo E.b (E.b+h)∈𝓝[>] E.b := Ioo_mem_nhdsGT (lt_add_of_pos_right _ hp)
  have regularL : Ioo E.p E.b∈𝓝[<] E.b := Ioo_mem_nhdsLT E.times.2.2.1
  have regularR : Ioo E.b E.q∈𝓝[>] E.b := Ioo_mem_nhdsGT E.times.2.2.2.1
  obtain ⟨l,hl,regL⟩ := (Filter.Eventually.and left regularL).exists
  obtain ⟨r,hr,regR⟩ := (Filter.Eventually.and right regularR).exists
  exact E.after r regR ((agree l hl r hr).mp (E.before l regL))

theorem matched_event_slices_of_ordinary_comparison {ab : a<t} {j : Fin P.index.m} {ε : ℝ} {E : Event K}
    (D : ContactRuling K a t) (loss : LocalizedLoss K a t (P.site j) ε E)
    (C : MarkedCrossingChart E.toCrossingWindow) (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned j))
    (nh : ¬HasTrefoilHexagon K) (B : OrdinarySplitComparison E.toCrossingWindow)
    (labels : ∃ first, MarkedPrivatePair C E.b first) :
    ∀ᶠ s in 𝓝 E.b, ∀ (J : Finset (Fin P.index.m)), (∀ k∈J, P.site k∈F.later (P.site j)) →
      ∀ h : ℝ, |h|<1/4 → P.MatchedRoundSlice ab j E C M s h J := by
  filter_upwards [P.matched_empty_slice loss C M] with s empty
  intro J _ h small
  by_cases zero : J=∅
  · exact zero ▸ empty h small
  obtain ⟨fan⟩ := sourceFan_at_localized_event D loss
  obtain ⟨_,both⟩ := labels
  exact (compare_in_loss_window fan B both nh).elim

private theorem no_span_on_event_left {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (fan : Slide.SourceFan K E.a E.b) :
    ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b ∧ ¬Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s)) := by
  have regularR : Ioo E.b E.q∈𝓝[>] E.b := Ioo_mem_nhdsGT E.times.2.2.2.1
  have regularL : Ioo E.p E.b∈𝓝[<] E.b := Ioo_mem_nhdsLT E.times.2.2.1
  filter_upwards [regularL,physical_crossing_of_spanning_sphere C fan] with s left compare
  refine ⟨left,?_⟩
  rintro ⟨sphere⟩
  obtain ⟨r,reg,iso⟩ := (Filter.Eventually.and regularR compare).exists
  exact E.after r reg ((iso sphere).symm.trans (E.before s left))

theorem matched_event_slices_of_regular_private_pairs {ab : a<t} {j : Fin P.index.m} {ε : ℝ} {E : Event K}
    (D : ContactRuling K a t) (loss : LocalizedLoss K a t (P.site j) ε E)
    (C : MarkedCrossingChart E.toCrossingWindow) (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned j))
    (nh : ¬HasTrefoilHexagon K) (B : ∀ first, CompatibleSliceSpheres C first)
    (labels : ∃ᶠ s in 𝓝[<] E.b, ∃ first, MarkedPrivatePair C s first) :
    ∀ᶠ s in 𝓝 E.b, ∀ (J : Finset (Fin P.index.m)), (∀ k∈J, P.site k∈F.later (P.site j)) →
      ∀ h : ℝ, |h|<1/4 → P.MatchedRoundSlice ab j E C M s h J := by
  filter_upwards [P.matched_empty_slice loss C M] with s empty
  intro J _ h small
  by_cases zero : J=∅
  · exact zero ▸ empty h small
  obtain ⟨fan⟩ := sourceFan_at_localized_event D loss
  have within : 𝓝[<] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have spheres := eventually_all.mpr (fun first : Bool => ((compatible_slice_spheres_iff C first).mp (B first)).filter_mono within)
  have regular := no_span_on_event_left C fan
  have eligible := (C.local_tangle.and C.smoothingCircles_bandSurgery).filter_mono within
  obtain ⟨v,⟨first,pair⟩,⟨left,missing⟩,can,⟨model,surgery⟩,circles⟩ :=
    (labels.and_eventually (regular.and (spheres.and (eligible.and (C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds))))).exists
  have emb := (C.box v).isEmbedding.comp (chordBand_isEmbedding (nonzero_of_model model))
  exact (missing (can first (E.before v left) emb (fun e => (circles.1 e).1) surgery (pair.split nh))).elim

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
