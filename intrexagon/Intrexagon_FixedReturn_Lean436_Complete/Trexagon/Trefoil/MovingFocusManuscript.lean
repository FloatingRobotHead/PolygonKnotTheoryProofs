import TrexagonCompat
import Trefoil.MovingFocusCompletion
import ManuscriptStatement

namespace Trefoil.OneHole.Extraction
open Set RegressionHit
noncomputable section

theorem trexagon_manuscript_after_moving_focus
    (band : ∀ K, OrdinarySplitDiskSupply K)
    (remaining : ∀ (K : AnalyticKnot) (a t i : ℝ) (D : ContactRuling K a t),
      ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
      a∈Ico (0:ℝ) 1 → Exposed K a → GoodPlaneAnchor K a → contact K a t →
      i∈physicalSites K a t → (∃ j∈physicalSites K a t, j≠i) →
      ((rulingDet K D.tracking.endpoint a≠0 ∧ (∀ x, ¬FocalCoordinate K D.tracking.endpoint a x)) ∨
       (rulingDet K D.tracking.endpoint a=0 ∧ FixedFocalHits D.tracking)) →
      ¬LossAtAllScales K a t i) : Manuscript.ManuscriptClaim := by
  apply Manuscript.mainClaim_iff_manuscriptClaim.mp
  intro K kn
  by_contra nh
  obtain ⟨a,t,i,ha,ex,good,ct,site,loss,⟨cases⟩,j,atJ,diff⟩ :=
    classified_multiple_loss_of_counterexample K kn nh
  cases cases with
  | single D only => exact diff (only j atJ)
  | nondevelopable D multi rank regular =>
      exact remaining K a t i D kn nh ha ex good ct site multi (.inl ⟨rank,regular⟩) loss
  | developableWithoutMovingFocus D multi rank fixed =>
      exact remaining K a t i D kn nh ha ex good ct site multi (.inr ⟨rank,fixed⟩) loss
  | developableWithMovingFocus D _ _ G =>
      exact nh (G.trefoil_of_classified_moving_focus_and_ordinary_disk D ha ex good kn loss (band K))

end
end Trefoil.OneHole.Extraction
