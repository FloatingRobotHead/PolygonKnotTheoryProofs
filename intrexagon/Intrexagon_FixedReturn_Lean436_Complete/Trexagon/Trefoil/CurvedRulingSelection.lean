import TrexagonCompat
import Trefoil.StationarySourceModels
import Trefoil.StationarySplitReduction

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Chunk9 RegressionHit
open scoped Topology
open private focal_alternatives from Trefoil.ClassifiedLoss
noncomputable section

theorem selected_loss_with_bend (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve)) :
    ∃ (a t i : ℝ) (D : ContactRuling K a t), Selected K a t i ∧ GoodPlaneAnchor K a ∧
      (rulingDet K D.tracking.endpoint a=0 → rulingBend K D.tracking.endpoint a≠0) := by
  classical
  have np := nonplanar_of_knotted K knotted
  obtain ⟨bad,count,track⟩ := generic_full_line_tracking_test K (rulingBend K)
    (fun _ _ => rulingBend_analytic K)
  obtain ⟨flat,fin,torsion⟩ := generic_tangent_torsion K np
  let choose := good_plane_anchor_choice K np
  obtain ⟨a,ha,out,ex,finite,fans,t,turn,ct,i,hi,loss,all,_,_⟩ :=
    selected_loss_with_line_data_with_choice K knotted _ (choose.union_countable (count.union fin.countable))
  have good : GoodPlaneAnchor K a := by
    by_contra badPlane
    exact out (.inl ⟨Ico_subset_Icc_self ha,badPlane⟩)
  have ne := Cap.distinct_anchor K ha turn
  obtain ⟨R,stable⟩ := track a (fun h => out (.inr (.inl h))) t ne turn ct finite
  have anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a] := by
    apply linearIndependent_fin2.mpr
    refine ⟨K.regular a,?_⟩
    intro k eq
    apply PhysicalWall.exposed_no_tangent_secant ex ne k
    change k • deriv K.curve a=K.curve t-K.curve a at eq
    rw [eq]; abel
  let D : ContactRuling K a t :=
    ⟨R,ne,anchor,all,fans,torsion a ha (fun h => out (.inr (.inr h))),finite⟩
  exact ⟨a,t,i,D,⟨ha,ex,ct,hi,loss⟩,good,fun rank => D.bend_nonzero_of_persistent rank stable⟩

theorem selected_cases_with_stationary_model (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ (a t i : ℝ) (D : ContactRuling K a t), Selected K a t i ∧ GoodPlaneAnchor K a ∧
      (∃ j ∈ physicalSites K a t, j≠i) ∧
      ((rulingDet K D.tracking.endpoint a≠0 ∧ (∀ x, ¬FocalCoordinate K D.tracking.endpoint a x)) ∨
       (rulingDet K D.tracking.endpoint a=0 ∧ FixedFocalHits D.tracking ∧ StationarySiteModels K a t) ∨
       (rulingDet K D.tracking.endpoint a=0 ∧ Nonempty (RegressionHit D.tracking))) := by
  classical
  obtain ⟨a,t,i,D,sel,good,bend⟩ := selected_loss_with_bend K knotted
  have turn := sel.loss.in_source_turn
  have multiple : ∃ j ∈ physicalSites K a t, j≠i := by
    by_contra! only
    exact (excludesLoss_iff_not_all_scales.mp
      (single_site_excludes_loss K knotted free turn.2 sel.active only D good)) sel.loss
  refine ⟨a,t,i,D,sel,good,multiple,?_⟩
  by_cases rank : rulingDet K D.tracking.endpoint a=0
  · rcases focal_alternatives D sel.exposed (nonplanar_of_knotted K knotted) with moving | fixed
    · exact .inr (.inr ⟨rank,moving⟩)
    · exact .inr (.inl ⟨rank,fixed,D.stationary_models_of_bend turn rank fixed (bend rank)⟩)
  · exact .inl ⟨rank,D.tracking.no_focus_of_rank_three rank⟩

theorem manuscript_of_physical_switches_and_ordinary_disk (switches : PhysicalSwitchSupply)
    (disk : ∀ K, OrdinarySplitDiskSupply K) : Manuscript.ManuscriptClaim := by
  apply Manuscript.mainClaim_iff_manuscriptClaim.mp
  intro K knotted
  by_contra free
  obtain ⟨a,t,i,D,sel,good,multiple,nondev | stationary | moving⟩ :=
    selected_cases_with_stationary_model K knotted free
  · obtain ⟨rank,noFocus⟩ := nondev
    have facts : Facts .nondevelopable K a t i :=
      ⟨good,multiple,ContactCase.nondevelopable D multiple rank noFocus,rfl⟩
    obtain ⟨_,P,all⟩ := switches K a t i knotted free sel facts
    obtain ⟨j,changes⟩ := P.exists_changing_switch sel.loss
    exact changes (all j)
  · exact free (stationary_trefoil_of_models_and_disk D sel good knotted stationary.2.2 (disk K))
  · obtain ⟨_,⟨G⟩⟩ := moving
    exact free (G.trefoil_of_classified_moving_focus_and_ordinary_disk D sel.anchor sel.exposed good
      knotted sel.loss (disk K))
end
end Trefoil.OneHole.Extraction.ProofBlocks
