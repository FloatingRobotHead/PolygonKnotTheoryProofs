import TrexagonCompat
import TrexagonDirectSamplingChamber
import NondevelopableTemplate

namespace Trefoil.DirectSampling
open Set
noncomputable section

theorem polygon_of_chamberSigns (v : Fin 6 → Space) (σ : ℝ)
    (h : ChamberSigns σ (homogeneous v)) :
    let V : Fin 6 → Space := ![v 1, v 2, v 3, v 4, v 5, v 0]
    Function.Injective (polygonMap V) ∧
      ∃ m, AmbientIsotopic (range (polygonMap V)) (torusTrefoil m) := by
  have nz : signedMinor (homogeneous v) .frame ≠ 0 := by
    intro eq
    have pos := h .frame
    rw [eq, mul_zero] at pos
    exact (lt_irrefl _ pos)
  exact Nondevelopable.chamber_trefoil (chamber_of_signs v σ h) (independent_of_frame v nz)

end
end Trefoil.DirectSampling
