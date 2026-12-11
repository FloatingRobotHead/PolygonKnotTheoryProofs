import TrexagonCompat
import StandardTorusProfiles

namespace Trefoil.OneHole.Extraction.SideDiagram
noncomputable section
set_option maxHeartbeats 4000000

theorem gauge_order (p : ScreenPlane) :
    triangleGauge p < pentagonGauge p ↔
      0 < 11*p.1+5*p.2 ∧ 0 < 5*p.1+27*p.2 := by
  dsimp only [triangleGauge,pentagonGauge]
  simp only [max_def,min_def]
  split_ifs <;> constructor
  all_goals first
    | (intro h; constructor <;> linarith)
    | (rintro ⟨h,j⟩; linarith)

theorem gauge_eq (p : ScreenPlane) :
    triangleGauge p = pentagonGauge p ↔
      (11*p.1+5*p.2=0 ∧ 0 ≤ 5*p.1+27*p.2) ∨
      (5*p.1+27*p.2=0 ∧ 0 ≤ 11*p.1+5*p.2) ∨
      (p.1=p.2 ∧ p.1≤0) := by
  dsimp only [triangleGauge,pentagonGauge]
  simp only [max_def,min_def]
  split_ifs <;> constructor
  all_goals first
    | (intro h; first | left; constructor <;> linarith
                      | right; left; constructor <;> linarith
                      | right; right; constructor <;> linarith)
    | (rintro (⟨h,j⟩|⟨h,j⟩|⟨h,j⟩) <;> linarith)

end
end Trefoil.OneHole.Extraction.SideDiagram
