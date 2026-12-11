import TrexagonCompat
import TrexagonDirectSamplingTransfer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Trefoil.DirectSampling
open Set Filter
open scoped Topology
noncomputable section

theorem det4_eq_matrix_det (a b c d : Row) :
    det4 a b c d = Matrix.det (![a,b,c,d] : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change det4 a b c d = (-1:ℝ)^0*a 0*(b 1*c 2*d 3-b 1*c 3*d 2-b 2*c 1*d 3+
      b 2*c 3*d 1+b 3*c 1*d 2-b 3*c 2*d 1) +
    (-1:ℝ)^1*a 1*(b 0*c 2*d 3-b 0*c 3*d 2-b 2*c 0*d 3+b 2*c 3*d 0+b 3*c 0*d 2-b 3*c 2*d 0) +
    (-1:ℝ)^2*a 2*(b 0*c 1*d 3-b 0*c 3*d 1-b 1*c 0*d 3+b 1*c 3*d 0+b 3*c 0*d 1-b 3*c 1*d 0) +
    (-1:ℝ)^3*a 3*(b 0*c 1*d 2-b 0*c 2*d 1-b 1*c 0*d 2+b 1*c 2*d 0+b 2*c 0*d 1-b 2*c 1*d 0)
  simp only [det4, longitudinal, transverse]
  ring

def inCoordinates (T : Matrix (Fin 4) (Fin 4) ℝ) (p : Row) : Row :=
  fun j => ∑ k, p k * T k j

theorem det4_inCoordinates (T : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Row) :
    det4 (inCoordinates T a) (inCoordinates T b) (inCoordinates T c) (inCoordinates T d) =
    det4 a b c d * T.det := by
  rw [det4_eq_matrix_det,det4_eq_matrix_det,← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem signs_inCoordinates (T : Matrix (Fin 4) (Fin 4) ℝ) (P : Samples) (σ : ℝ) :
    ChamberSigns σ (fun i => inCoordinates T (P i)) ↔ ChamberSigns (σ*T.det) P := by
  have e (j : Minor) : signedMinor (fun i => inCoordinates T (P i)) j = T.det*signedMinor P j := by
    cases j <;> simp only [signedMinor, det4_inCoordinates] <;> ring
  constructor <;> intro h j <;> have h' := h j
  · rw [e, ←mul_assoc] at h'
    exact h'
  · rw [e, ←mul_assoc]
    exact h'

end
end Trefoil.DirectSampling
