import TrexagonCompat
import Trefoil.ExposedPlaneAnchor
import Trefoil.AnchoredLossResolution
import Trefoil.SingleSiteEndpointFocus

namespace Trefoil.OneHole.Extraction
open Set Tangle
noncomputable section

theorem classified_loss_with_isolated_outward_tangent (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K) :
    ∃ a t i : ℝ, a∈Ico (0:ℝ) 1 ∧ Exposed K a ∧ GoodPlaneAnchor K a ∧
      contact K a t ∧ i∈physicalSites K a t ∧ LossAtAllScales K a t i ∧
      Nonempty (ContactCase K a t i) ∧
      ((∀ j∈physicalSites K a t, j=i) → ∃ (R : ContactRuling K a t) (P : RegressionHit R.tracking)
        (c : ℝ), P.u=t ∧ P.z=1 ∧ 0<c ∧ K.curve t-K.curve a=c • deriv K.curve t ∧
        rulingDet K R.tracking.endpoint a=0) := by
  obtain ⟨a,t,i,ha,out,ex,ct,hi,loss,⟨cases⟩⟩ := classified_loss_with_anchor_choice K knotted _
    (good_plane_anchor_choice K (nonplanar_of_knotted K knotted))
  have good : GoodPlaneAnchor K a := Classical.byContradiction (fun miss => out ⟨Ico_subset_Icc_self ha,miss⟩)
  obtain ⟨E,loc⟩ := loss 1 one_pos
  have span : t<a+1 := by rw [←loc.anchor]; exact loc.bracket.2.2.1.trans E.times.2.2.2.2.2
  refine ⟨a,t,i,ha,ex,good,ct,hi,loss,⟨cases⟩,?_⟩
  intro single
  have apart (m : ∃ j∈physicalSites K a t, j≠i) : False :=
    m.elim (fun j ⟨hj,nj⟩ => nj (single j hj))
  cases cases with
  | single R _ =>
    have noHeight : ¬EndpointHeight K a t := fun h => (excludesLoss_iff_not_all_scales.mp
      (single_site_excludes_loss_at_good_anchor K knotted noHex span hi single ex R good h)) loss
    obtain ⟨P,c,u,z,cp,dir,rank,_,_⟩ := R.outward_focus_of_no_height ex
      ⟨(hi.1.1.trans hi.1.2).le,span.le⟩ noHeight
    exact ⟨R,P,c,u,z,cp,dir,rank⟩
  | nondevelopable _ m _ _ => exact False.elim (apart m)
  | developableWithoutMovingFocus _ m _ _ => exact False.elim (apart m)
  | developableWithMovingFocus _ m _ _ => exact False.elim (apart m)

end
end Trefoil.OneHole.Extraction
