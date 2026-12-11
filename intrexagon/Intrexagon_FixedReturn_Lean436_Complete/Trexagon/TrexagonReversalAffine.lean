import TrexagonCompat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Trefoil.RankThreeReversal
noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def reverseLinear : E ≃ₗ[ℝ] E where
  toFun v := !₂[-v 0,v 1,v 1-v 2]
  invFun v := !₂[-v 0,v 1,v 1-v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp [mul_sub]

def reverseSpatial : E ≃ᵃ[ℝ] E where
  toFun v := !₂[1-v 0,v 1,v 1-v 2]
  invFun v := !₂[1-v 0,v 1,v 1-v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  linear := reverseLinear
  map_vadd' v w := by ext i; fin_cases i <;> simp [reverseLinear] <;> ring

private def mirrorLinear : E ≃ₗ[ℝ] E where
  toFun v := !₂[v 0,-v 1,-v 2]
  invFun v := !₂[v 0,-v 1,-v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp

def mirrorSpatial : E ≃ᵃ[ℝ] E := mirrorLinear.toAffineEquiv

@[simp] theorem reverseSpatial_zero (v : E) : reverseSpatial v 0 = 1-v 0 := rfl
@[simp] theorem reverseSpatial_one (v : E) : reverseSpatial v 1 = v 1 := rfl
@[simp] theorem reverseSpatial_two (v : E) : reverseSpatial v 2 = v 1-v 2 := rfl
@[simp] theorem mirrorSpatial_zero (v : E) : mirrorSpatial v 0 = v 0 := rfl
@[simp] theorem mirrorSpatial_one (v : E) : mirrorSpatial v 1 = -v 1 := rfl
@[simp] theorem mirrorSpatial_two (v : E) : mirrorSpatial v 2 = -v 2 := rfl

end
end Trefoil.RankThreeReversal
