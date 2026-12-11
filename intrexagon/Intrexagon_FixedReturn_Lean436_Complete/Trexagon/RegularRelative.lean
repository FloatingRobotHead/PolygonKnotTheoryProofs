import TrexagonCompat
import RegularCylinder
import Trefoil.TangleWinding

namespace Trefoil.RegularResolution
open Set

theorem attached_graphs_of_relative
    (box : (ℝ × ℂ) ≃ₜ Space) (p q P Q : C(Time,ℂ))
    (exterior : Set Space) (outside : exterior ⊆ cylinderExterior box)
    (relative : Tangle.Relative p q P Q {0,1}) :
    AmbientIsotopicFixing (cylinderExterior box)
      (exterior ∪ graphStrand box p ∪ graphStrand box q)
      (exterior ∪ graphStrand box P ∪ graphStrand box Q) := by
  obtain ⟨H,level,start,marks,rim,faces⟩ := relative
  exact attached_graphs_of_motion box p q P Q exterior outside H level start rim
    (fun t z w hz => faces z (by simpa using! hz) t w) marks

theorem same_crossing_attached_graphs
    (box : (ℝ × ℂ) ≃ₜ Space) (p q P Q : C(Time,ℂ))
    (exterior : Set Space) (outside : exterior ⊆ cylinderExterior box)
    (inside : ∀ z, max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖) < 1)
    (onEnds : ∀ z ∈ ({0,1} : Set Time), p z=P z ∧ q z=Q z)
    (signs : ∀ z, (0 < (q z-p z).re ∧ 0 < (Q z-P z).re) ∨
      ((q z-p z).re < 0 ∧ (Q z-P z).re < 0) ∨
      (0 < (q z-p z).im ∧ 0 < (Q z-P z).im) ∨
      ((q z-p z).im < 0 ∧ (Q z-P z).im < 0)) :
    AmbientIsotopicFixing (cylinderExterior box)
      (exterior ∪ graphStrand box p ∪ graphStrand box q)
      (exterior ∪ graphStrand box P ∪ graphStrand box Q) :=
  attached_graphs_of_relative box p q P Q exterior outside
    (Tangle.same_crossing_chart p q P Q {0,1} inside onEnds signs)

end Trefoil.RegularResolution
