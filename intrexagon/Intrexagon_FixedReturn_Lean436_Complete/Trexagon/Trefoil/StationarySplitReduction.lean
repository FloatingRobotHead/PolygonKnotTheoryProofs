import TrexagonCompat
import Trefoil.StationaryClassifiedOrder
import Trefoil.StationaryVertexSites
import Trefoil.ClassifiedSpectatorTransfer
import Trefoil.MovingFocusManuscript
import Trefoil.ClassifiedOrdinarySwitches

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Chunk9 RegressionHit PhysicalWall
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem stationary_models_give_recurring_split (D : ContactRuling K a t)
    (selected : Selected K a t i) (good : GoodPlaneAnchor K a)
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (models : StationarySiteModels K a t) : RecurringSplitLoss K a t :=
  recurring_of_aligned D selected.anchor selected.exposed good knotted free selected.loss
    ((stationary_order_or_trefoil_of_models selected models).resolve_right free)

theorem stationary_trefoil_of_models_and_disk (D : ContactRuling K a t) (selected : Selected K a t i)
    (good : GoodPlaneAnchor K a) (knotted : ¬IsUnknot (range K.curve))
    (models : StationarySiteModels K a t) (disk : OrdinarySplitDiskSupply K) : HasTrefoilHexagon K := by
  by_contra free
  exact no_recurring_split_loss_of_ordinary_disk selected.exposed disk
    (stationary_models_give_recurring_split D selected good knotted free models)

noncomputable def StationaryModelSupply : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ) (D : ContactRuling K a t),
    ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
    Selected K a t i → GoodPlaneAnchor K a → (∃ j∈physicalSites K a t, j≠i) →
    rulingDet K D.tracking.endpoint a=0 → FixedFocalHits D.tracking → StationarySiteModels K a t

theorem manuscript_of_switches_stationary_models_and_disk (switches : PhysicalSwitchSupply)
    (models : StationaryModelSupply) (disk : ∀ K, OrdinarySplitDiskSupply K) :
    Manuscript.ManuscriptClaim := by
  apply trexagon_manuscript_after_moving_focus disk
  intro K a t i D knotted free anchor exposed good contact site multiple branch loss
  let selected : Selected K a t i := ⟨anchor,exposed,contact,site,loss⟩
  rcases branch with ⟨rank,noFocus⟩ | ⟨rank,fixed⟩
  · have facts : Facts .nondevelopable K a t i :=
      ⟨good,multiple,ContactCase.nondevelopable D multiple rank noFocus,rfl⟩
    obtain ⟨_,P,all⟩ := switches K a t i knotted free selected facts
    obtain ⟨j,changes⟩ := P.exists_changing_switch loss
    exact changes (all j)
  · exact free (stationary_trefoil_of_models_and_disk D selected good knotted
      (models K a t i D knotted free selected good multiple rank fixed) (disk K))

end
end Trefoil.OneHole.Extraction.ProofBlocks
