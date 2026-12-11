import TrexagonCompat
import CurvedModelCoordinates

namespace Trefoil.Nondevelopable
open Set OneHole.Extraction.CurvedModel
noncomputable section

def template (b k : ℝ) : Fin 6 → Space :=
  ![!₂[0,0,0], !₂[1,-1,0], !₂[1,1,0],
    !₂[b,0,-1], !₂[b,0,1], !₂[1+2*k,k,-k]]

def templateChamber (b k : ℝ) (hb : b ∈ Ioo 0 1) (hk : 0 < k) :
    Chamber ((template b k) 3) ((template b k) 4) ((template b k) 5)
      ((template b k) 0) ((template b k) 1) ((template b k) 2) := by
  let M := (1+(3-b)*k)/2
  let Q := (3-b)*k
  let U := (1+(1-b)*k)/2
  have bp := hb.1
  have oneb := sub_pos.mpr hb.2
  have threeb : 0 < 3-b := by linarith
  have mp : 0 < M := by dsimp [M]; positivity
  have qp : 0 < Q := mul_pos threeb hk
  have up : 0 < U := by dsimp [U]; positivity
  have cross : 2*(1-b)*k < Q := by dsimp [Q]; nlinarith only [mul_pos (add_pos zero_lt_one bp) hk]
  have height : U < M := by dsimp [U,M]; linarith only [hk]
  have es : 1-1/b+2*(1-b)/b+1 = 1/b := by field_simp <;> ring
  have ls : 1+k/M-Q/M+U/M = 1/M := by field_simp; dsimp [M,Q,U]; ring
  refine ⟨1/b,2*(1-b)/b,1,k/M,Q/M,U/M,by positivity,by positivity,one_pos,
    div_pos hk mp,div_pos qp mp,div_pos up mp,?_,(div_lt_one mp).mpr height,
    es.symm ▸ (one_div_pos.mpr bp),ls.symm ▸ (one_div_pos.mpr mp),?_,?_⟩
  · calc
      (2*(1-b)/b)*(k/M) = (2*(1-b)*k)/(b*M) := by ring
      _ < Q/(b*M) := (div_lt_div_iff_of_pos_right (mul_pos bp mp)).mpr cross
      _ = (1/b)*(Q/M) := by ring
  · rw [es]
    ext j; fin_cases j <;> simp [template,PiLp.smul_apply,PiLp.add_apply] <;> field_simp <;> ring
  · rw [ls]
    ext j; fin_cases j <;> simp [template,PiLp.smul_apply,PiLp.add_apply] <;>
      field_simp <;> dsimp [M,Q,U] <;> ring

end
end Trefoil.Nondevelopable
