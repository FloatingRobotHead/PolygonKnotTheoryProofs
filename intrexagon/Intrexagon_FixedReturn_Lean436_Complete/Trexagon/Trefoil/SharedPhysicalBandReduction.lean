import TrexagonCompat
import Trefoil.CanonicalSwitchComparison
import Trefoil.ReboxedEventComparison

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Nondevelopable RegressionHit Chunk9
open scoped Topology
open private nonzero_of_model from Trefoil.IsolatedBandSphere
noncomputable section

noncomputable def SplitResolutionSpanningSpheres : Prop :=
  ∀ (D : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (k : ℝ),
    IsCompact S → IsUnknot S → k≠0 → |k|<1/4 →
    (∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z)) →
    (∃ W : Space ≃ₜ Space, ∃ r>0, SeparatedSmoothing W r (bandSmoothing (D ∘ chordBand k) S)) →
    Nonempty (PhysicalBandSphereData D k (bandSmoothing (D ∘ chordBand k) S))

noncomputable def CanonicalSmoothingSplits : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ), ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
    Selected K a t i → Facts .nondevelopable K a t i →
    ∃ (F : WallData K a t) (P : F.ProtectedCube), ∀ j,
      ∃ W : Space ≃ₜ Space, ∃ r>0, SeparatedSmoothing W r (P.surgery j (before P.color (P.color j) j))

theorem SplitResolutionSpanningSpheres.on_window (spheres : SplitResolutionSpanningSpheres)
    {K : AnalyticKnot} (E : CrossingWindow K) (C : MarkedCrossingChart E) (first : Bool) :
    UnknottedSliceBandSpheres C first := by
  apply (compatible_slice_spheres_iff C first).mp
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have window : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.L E.R := isOpen_Ioo.mem_nhds
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  filter_upwards [C.local_tangle,(small.and (window.and C.cylinder_trace)).filter_mono nhdsWithin_le_nhds]
    with s model data
  intro unk _ circles surgery sep
  obtain ⟨W,r,rp,inside,outside⟩ := sep
  have split : SeparatedSmoothing W r (bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)) := by
    refine ⟨C.smoothingCircle s first,C.smoothingCircle s (!first),circles _,circles _,?_,inside,outside⟩
    cases first
    · exact surgery
    · simpa only [Bool.not_true,union_comm] using! surgery
  have compact : IsCompact (E.D.family s) := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self data.2.1)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
  exact surgery ▸ spheres _ _ _ compact unk (nonzero_of_model model) data.1 data.2.2 ⟨W,r,rp,split⟩

theorem SplitResolutionSpanningSpheres.on_event (spheres : SplitResolutionSpanningSpheres)
    {K : AnalyticKnot} (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow) (first : Bool) :
    UnknottedSliceBandSpheres C first :=
  spheres.on_window E.toCrossingWindow C first

theorem canonical_status_of_one_split (spheres : SplitResolutionSpanningSpheres)
    {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube) (ab : a<t)
    (j : Fin P.index.m) (split : ∃ W : Space ≃ₜ Space, ∃ r>0,
      SeparatedSmoothing W r (P.surgery j (before P.color (P.color j) j))) : P.switchStatus j := by
  let u := before P.color (P.color j) j
  let v := after P.color (P.color j) j
  obtain ⟨M,_,_,old,new,status⟩ := P.canonical_switch_on_physical_bands ab j
  obtain ⟨W,r,rp,sep⟩ := split
  have eligible (w : Fin P.index.m → Bool)
      (eq : bandSmoothing (M.box ∘ chordBand (signedElbowHeight (w j))) (P.resolve w)=P.surgery j u)
      (unk : IsUnknot (P.resolve w)) :
      Nonempty (PhysicalBandSphereData M.box (signedElbowHeight (w j)) (P.surgery j u)) := by
    let b (k : WallData.Site (K:=K) (a:=a) (d:=t)) := w (P.index.returned.symm k)
    have val : b (P.index.returned j)=w j := by simp [b]
    have nz : signedElbowHeight (w j)≠0 := by cases w j <;> norm_num [signedElbowHeight]
    have small : |signedElbowHeight (w j)|<1/4 := by cases w j <;> norm_num [signedElbowHeight,abs_div]
    have trace := M.trace b
    rw [val] at trace
    rw [←eq]
    exact spheres _ _ _ (P.boxes.resolution_compact P.index b) unk nz small trace ⟨W,r,rp,eq.symm ▸ sep⟩
  exact status (eligible u old) (eligible v new)

theorem physical_switches_of_split_and_spanning (splits : CanonicalSmoothingSplits)
    (spheres : SplitResolutionSpanningSpheres) : PhysicalSwitchSupply := by
  intro K a t i knotted free sel facts
  obtain ⟨F,P,atSite⟩ := splits K a t i knotted free sel facts
  refine ⟨F,P,?_⟩
  intro j
  exact canonical_status_of_one_split spheres P sel.loss.in_source_turn.1 j (atSite j)

theorem no_recurring_split_of_spanning (spheres : SplitResolutionSpanningSpheres)
    {K : AnalyticKnot} {a t : ℝ} (D : ContactRuling K a t) : ¬RecurringSplitLoss K a t := by
  rintro ⟨j,_,every⟩
  obtain ⟨E,C,loc,_,_,split,_⟩ := every 1 one_pos
  obtain ⟨U,near,status⟩ := moving_event_status_near D loc C split (spheres.on_event E C true)
  obtain ⟨_,_,P,_,_,_,_⟩ := eventComparison_of_punctured_status E near status one_pos
  exact E.after _ P.rightInterior (P.sameStatus.mp (E.before _ P.leftInterior))

theorem manuscript_of_canonical_splits_and_spanning (splits : CanonicalSmoothingSplits)
    (spheres : SplitResolutionSpanningSpheres) : Manuscript.ManuscriptClaim := by
  apply Manuscript.mainClaim_iff_manuscriptClaim.mp
  intro K knotted
  by_contra free
  obtain ⟨a,t,i,D,sel,good,multiple,nondev | sta | focus⟩ := selected_cases_with_stationary_model K knotted free
  · have facts : Facts .nondevelopable K a t i :=
      ⟨good,multiple,ContactCase.nondevelopable D multiple nondev.1 nondev.2,rfl⟩
    obtain ⟨_,P,all⟩ := physical_switches_of_split_and_spanning splits spheres K a t i knotted free sel facts
    obtain ⟨j,changes⟩ := P.exists_changing_switch sel.loss
    exact changes (all j)
  · exact no_recurring_split_of_spanning spheres D (stationary_models_give_recurring_split D sel good knotted free sta.2.2)
  · obtain ⟨G⟩ := focus.2
    exact no_recurring_split_of_spanning spheres D
      (G.classified_moving_focus_physical_split D sel.anchor sel.exposed good knotted free sel.loss)

end
end Trefoil.OneHole.Extraction.ProofBlocks
