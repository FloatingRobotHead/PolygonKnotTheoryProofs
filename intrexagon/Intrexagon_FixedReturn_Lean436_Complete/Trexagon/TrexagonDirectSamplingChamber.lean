import TrexagonCompat
import TrexagonDirectSamplingIdentities
import CurvedModelCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Trefoil.DirectSampling
open Set OneHole.Extraction.CurvedModel
noncomputable section

def homogeneous (v : Fin 6 → Space) : Samples := fun i => affineRow (fun j => v i j)

theorem independent_of_frame (v : Fin 6 → Space)
    (h : signedMinor (homogeneous v) .frame ≠ 0) :
    LinearIndependent ℝ ![v 1-v 0, v 4-v 0, v 5-v 0] := by
  let V : Fin 3 → Space := ![v 1-v 0, v 4-v 0, v 5-v 0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => V j i
  have hd : M.det = -signedMinor (homogeneous v) .frame := by
    simp [Matrix.det_fin_three, M, V, signedMinor, homogeneous, affineRow, det4,
      longitudinal, transverse, PiLp.sub_apply] <;> ring
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (hd.trans_ne (neg_ne_zero.mpr h))))
  change LinearIndependent ℝ V
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hz : M.mulVec c = M.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext j
    have he := congrArg (fun p : Space => p j) hc
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.add_apply,
      PiLp.smul_apply, mul_comm] using he
  exact congrFun (inj hz) i

def chamber_of_signs (v : Fin 6 → Space) (σ : ℝ)
    (h : ChamberSigns σ (homogeneous v)) :
    Chamber (v 1) (v 2) (v 3) (v 4) (v 5) (v 0) := by
  let P := homogeneous v
  let w := weight σ P
  have pos (j : Minor) : 0 < w j := h j
  have es := weight_early σ P 0
  have ls := weight_late σ P 0
  change w .frame * 1 = -w .early₁*1 + w .early₂*1 + w .early₃*1 + w .early₄*1 at es
  change w .frame * 1 = w .late₁*1 - w .late₂*1 + w .late₃*1 + w .late₄*1 at ls
  simp only [mul_one] at es ls
  have he4 := pos .early₄
  have hl4 := pos .late₄
  have etotal : 1 - w .early₁/w .early₄ + w .early₂/w .early₄ + w .early₃/w .early₄ =
      w .frame/w .early₄ := by
    calc
      _ = (w .early₄ - w .early₁ + w .early₂ + w .early₃)/w .early₄ := by
        field_simp [ne_of_gt he4] <;> ring
      _ = _ := by congr 1 <;> linarith only [es]
  have ltotal : 1 + w .late₁/w .late₄ - w .late₂/w .late₄ + w .late₃/w .late₄ =
      w .frame/w .late₄ := by
    calc
      _ = (w .late₄ + w .late₁ - w .late₂ + w .late₃)/w .late₄ := by
        field_simp [ne_of_gt hl4] <;> ring
      _ = _ := by congr 1 <;> linarith only [ls]
  refine ⟨w .early₁/w .early₄, w .early₂/w .early₄, w .early₃/w .early₄,
    w .late₁/w .late₄, w .late₂/w .late₄, w .late₃/w .late₄,
    div_pos (pos _) he4, div_pos (pos _) he4, div_pos (pos _) he4,
    div_pos (pos _) hl4, div_pos (pos _) hl4, div_pos (pos _) hl4, ?_, ?_,
    etotal.symm ▸ div_pos (pos _) he4, ltotal.symm ▸ div_pos (pos _) hl4, ?_, ?_⟩
  · have cross : w .early₁ * w .late₂ - w .early₂ * w .late₁ = w .frame * w .cross :=
      weight_cross σ P
    have ordered : w .early₂ * w .late₁ < w .early₁ * w .late₂ := by
      linarith only [cross, mul_pos (pos .frame) (pos .cross)]
    rw [div_mul_div_comm, div_mul_div_comm]
    exact (div_lt_div_iff_of_pos_right (mul_pos he4 hl4)).mpr ordered
  · have height : w .early₃ * w .late₄ - w .early₄ * w .late₃ = w .frame * w .height :=
      weight_height σ P
    apply (div_lt_div_iff₀ hl4 he4).mpr
    linarith only [height, mul_pos (pos .frame) (pos .height),
      mul_comm (w .early₄) (w .late₃)]
  · rw [etotal]
    ext j
    have row : w .frame * v 2 j = -w .early₁ * v 1 j + w .early₂ * v 4 j +
        w .early₃ * v 5 j + w .early₄ * v 0 j := by
      simpa only [P, homogeneous, affineRow_succ] using! weight_early σ P j.succ
    change (w .frame/w .early₄) * v 2 j = -(w .early₁/w .early₄) * v 1 j +
      (w .early₂/w .early₄) * v 4 j + (w .early₃/w .early₄) * v 5 j + v 0 j
    have scaled := congrArg (fun x : ℝ => x / w .early₄) row
    convert! scaled using 1 <;> field_simp [ne_of_gt he4] <;> ring
  · rw [ltotal]
    ext j
    have row : w .frame * v 3 j = w .late₁ * v 1 j - w .late₂ * v 4 j +
        w .late₃ * v 5 j + w .late₄ * v 0 j := by
      simpa only [P, homogeneous, affineRow_succ] using! weight_late σ P j.succ
    change (w .frame/w .late₄) * v 3 j = (w .late₁/w .late₄) * v 1 j +
      -(w .late₂/w .late₄) * v 4 j + (w .late₃/w .late₄) * v 5 j + v 0 j
    have scaled := congrArg (fun x : ℝ => x / w .late₄) row
    convert! scaled using 1 <;> field_simp [ne_of_gt hl4] <;> ring

end
end Trefoil.DirectSampling
