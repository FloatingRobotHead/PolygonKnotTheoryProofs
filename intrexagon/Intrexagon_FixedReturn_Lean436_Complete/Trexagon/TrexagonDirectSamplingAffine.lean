import TrexagonCompat
import TrexagonDirectSamplingExclusions

namespace Trefoil.DirectSampling
open Set
noncomputable section

def coordinateMatrix (L : Fin 3 → Space →L[ℝ] ℝ) (o : Space) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1,-(L 0 o),-(L 1 o),-(L 2 o)],
    ![0,L 0 !₂[1,0,0],L 1 !₂[1,0,0],L 2 !₂[1,0,0]],
    ![0,L 0 !₂[0,1,0],L 1 !₂[0,1,0],L 2 !₂[0,1,0]],
    ![0,L 0 !₂[0,0,1],L 1 !₂[0,0,1],L 2 !₂[0,0,1]]]

def inSpatialFrame (L : Fin 3 → Space →L[ℝ] ℝ) (o p : Space) : Space :=
  !₂[L 0 (p-o),L 1 (p-o),L 2 (p-o)]

private theorem expand_linear (L : Space →L[ℝ] ℝ) (p : Space) :
    L p = p 0 * L !₂[1,0,0] + p 1 * L !₂[0,1,0] + p 2 * L !₂[0,0,1] := by
  have basis_eq : p = p 0 • (!₂[1,0,0] : Space) + p 1 • (!₂[0,1,0] : Space) +
      p 2 • (!₂[0,0,1] : Space) := by
    ext j
    fin_cases j <;> simp [PiLp.smul_apply,PiLp.add_apply]
  calc
    _ = L (p 0 • (!₂[1,0,0] : Space) + p 1 • (!₂[0,1,0] : Space) +
      p 2 • (!₂[0,0,1] : Space)) := congrArg L basis_eq
    _ = _ := by simp

theorem sourceRow_inSpatialFrame (L : Fin 3 → Space →L[ℝ] ℝ) (o p : Space) :
    sourceRow (inSpatialFrame L o p) = inCoordinates (coordinateMatrix L o) (sourceRow p) := by
  funext j
  fin_cases j
  · simp [sourceRow,inSpatialFrame,inCoordinates,coordinateMatrix,Fin.sum_univ_four]
  all_goals
    simp [sourceRow,inSpatialFrame,inCoordinates,coordinateMatrix,Fin.sum_univ_four]
  · linarith only [expand_linear (L 0) p]
  · linarith only [expand_linear (L 1) p]
  · linarith only [expand_linear (L 2) p]

theorem samples_of_frame {f : ℝ → Space} (L : Fin 3 → Space →L[ℝ] ℝ) (o : Space)
    (h : HasChamberSamples (fun s => inSpatialFrame L o (f s))) : HasChamberSamples f := by
  obtain ⟨t,order,span,σ,signs⟩ := h
  refine ⟨t,order,span,σ*(coordinateMatrix L o).det,?_⟩
  apply (signs_inCoordinates _ _ _).mp
  simpa only [sourceRow_inSpatialFrame] using! signs

theorem unrotate_one (v : Fin 6 → Space)
    (h : Function.Injective (polygonMap (![v 1,v 2,v 3,v 4,v 5,v 0] : Fin 6 → Space))) :
    Function.Injective (polygonMap v) ∧
    range (polygonMap (![v 1,v 2,v 3,v 4,v 5,v 0] : Fin 6 → Space)) = range (polygonMap v) := by
  let V : Fin 6 → Space := ![v 1,v 2,v 3,v 4,v 5,v 0]
  have back (i : Fin 6) (u : Ico (0:ℝ) 1) : polygonMap V (i-1,u) = polygonMap v (i,u) := by
    fin_cases i <;> rfl
  have fore (i : Fin 6) (u : Ico (0:ℝ) 1) : polygonMap V (i,u) = polygonMap v (i+1,u) := by
    fin_cases i <;> rfl
  constructor
  · rintro ⟨i,u⟩ ⟨j,w⟩ eq
    have e := h ((back i u).trans (eq.trans (back j w).symm))
    obtain ⟨ei,ew⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa using! congrArg (fun k : Fin 6 => k+1) ei) ew
  · ext x
    constructor
    · rintro ⟨⟨i,u⟩,rfl⟩
      exact ⟨(i+1,u),(fore i u).symm⟩
    · rintro ⟨⟨i,u⟩,rfl⟩
      exact ⟨(i-1,u),back i u⟩

end
end Trefoil.DirectSampling
