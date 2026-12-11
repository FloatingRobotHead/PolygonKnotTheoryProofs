import TrexagonCompat
import SingleTransverseLoss

namespace Trefoil.OneHole.Extraction

open Set
noncomputable section

theorem single_loss_forces_tangency (K : AnalyticKnot) {a t i : ℝ}
    (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (loss : LossAtAllScales K a t i) (noHexagon : ¬HasTrefoilHexagon K) :
    endpointTangent K a i ∨ endpointTangent K a t := by
  classical
  by_contra h
  have activeNontangent : ¬endpointTangent K a i := fun e => h (.inl e)
  have terminalNontangent : ¬endpointTangent K a t := fun e => h (.inr e)
  have moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t] := by
    apply linearIndependent_fin2.mpr
    refine ⟨K.regular t,?_⟩
    intro c eq
    exact terminalNontangent ⟨c,eq.symm⟩
  have active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i] := by
    apply linearIndependent_fin2.mpr
    refine ⟨K.regular i,?_⟩
    intro c eq
    change c • deriv K.curve i=K.curve t-K.curve a at eq
    obtain ⟨z,_,hit⟩ := site.2
    apply activeNontangent
    refine ⟨z*c,?_⟩
    calc
      K.curve i-K.curve a=z • (K.curve t-K.curve a) := by
        rw [hit]
        unfold edge
        module
      _ = (z*c) • deriv K.curve i := by rw [←eq,mul_smul]
  exact noHexagon
    (single_transverse_loss_has_hexagon K site single exposed active moving loss)

end
end Trefoil.OneHole.Extraction
