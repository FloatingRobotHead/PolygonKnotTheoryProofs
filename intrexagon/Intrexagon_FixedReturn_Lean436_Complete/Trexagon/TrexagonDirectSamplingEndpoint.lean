import TrexagonCompat
import TrexagonDirectSamplingPolygon
import TrexagonDirectSamplingAffine
import CyclicSourceOrder

namespace Trefoil.DirectSampling
open Set
noncomputable section

theorem hasHexagon_of_chamberSamples (K : AnalyticKnot)
    (h : HasChamberSamples K.curve) : HasTrefoilHexagon K := by
  obtain ⟨t, order, span, σ, signs⟩ := h
  let v := K.curve ∘ t
  obtain ⟨hemb, m, iso⟩ := polygon_of_chamberSigns v σ signs
  obtain ⟨emb, heq⟩ := unrotate_one v hemb
  rw [heq] at iso
  exact hexagon_of_cyclic_source_order K t order span emb m iso

end
end Trefoil.DirectSampling
