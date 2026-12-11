import TrexagonCompat
import AxisPreservingCapGap
import CentralCornerTraces

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal ENNReal
noncomputable section

theorem whole_return_fixed_of_axis
    (H : Space ≃ₜ Space) (A B X : Space) (p : Space →L[ℝ] ℝ)
    {w : ℝ} (wp : 0<w) (atX : X=edge A B w)
    (pa : p (A-X)=1) (fixedX : H X=X) (fixedA : H A=A) (fixedB : H B=B)
    (line : ∀r : ℝ,∃s : ℝ,H (X+r • (A-X))=X+s • (A-X)) :
    H '' (edge A B '' Icc (0:ℝ) 1)=edge A B '' Icc (0:ℝ) 1 := by
  let r : ℝ := (w-1)/w
  have r1 : r≤1 := (div_le_one wp).mpr (by linarith)
  have edgeForm : edge X A=(fun s : ℝ => X+s • (A-X)) := by
    funext s
    dsimp [edge]
    module
  have same : (fun s : ℝ => X+s • (A-X)) '' Icc r 1=edge A B '' Icc (0:ℝ) 1 := by
    have im := left_ray_image A B wp (show w-1≤w by linarith)
    rw [←atX,edgeForm] at im
    simpa [r] using! im
  have formula (s : ℝ) : edge X A s=edge A B (w*(1-s)) := by
    rw [atX]
    dsimp [edge]
    module
  have rEnd : X+r • (A-X)=B := by
    rw [←congrFun edgeForm r,formula]
    have eq : w*(1-r)=1 := by dsimp [r];field_simp <;> ring
    simp [eq,edge]
  have pr : p (B-X)=r := by rw [←rEnd];simp [pa]
  have atOne : H (X+(A-X))=X+(A-X) := by simpa using! fixedA
  have im := homeomorph_axis_interval_image H X (A-X) p pa fixedX atOne line r1
  simp only [rEnd,fixedB,pr,one_smul,add_sub_cancel,fixedA,pa] at im
  simpa only [same] using! im

end
end Trefoil.Tangle
