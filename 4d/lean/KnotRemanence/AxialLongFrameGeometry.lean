module

public import KnotRemanence.AxialLongFrame

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

def axialLongLinear (N : PullSpace) (j : Fin 3) : PullSpace →ₗ[ℝ] PullSpace where
  toFun p :=
    let q := axisPermutation j p
    let M := axisPermutation j N
    pullPoint (q 0-(q 2/M 2)*M 0) (M 2*q 1-q 2*M 1) (q 2/M 2)
  map_add' p q := by
    funext k
    fin_cases j <;> fin_cases k <;> simp [axisPermutation,pullPoint,Pi.add_apply,add_div] <;> ring
  map_smul' c p := by
    funext k
    fin_cases j <;> fin_cases k <;>
      simp [axisPermutation,pullPoint,Pi.smul_apply,smul_eq_mul,mul_div_assoc] <;> ring

theorem axialLongFrame_linear {N : PullSpace} {j : Fin 3} (hN : N j ≠ 0) (p : PullSpace) :
    (axialLongFrame N j).homeomorph 1 p = axialLongLinear N j p := axialLongFrame_endpoint hN p

theorem axialLongLinear_height (N : PullSpace) (j : Fin 3) (p : PullSpace) :
    axialLongLinear N j p 2 = p j/N j := by
  change axisPermutation j p 2 / axisPermutation j N 2 = _
  rw [axisPermutation_height,axisPermutation_height]

theorem axialLongLinear_axis {N : PullSpace} {j : Fin 3} (hN : N j ≠ 0) :
    axialLongLinear N j N = pullPoint 0 0 1 := by
  funext k
  fin_cases j <;> fin_cases k <;> dsimp at hN <;> simp [axialLongLinear,axisPermutation,pullPoint,hN]

theorem axialLongLinear_same_fibers {N : PullSpace} {j : Fin 3} (hN : N j ≠ 0)
    (p q : PullSpace) :
    pullProjection (axialLongLinear N j p) = pullProjection (axialLongLinear N j q) ↔
      axialProject N j p = axialProject N j q := by
  rw [axialProject_eq_iff N j hN]
  constructor
  · intro he
    have h₀ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    refine ⟨(p j-q j)/N j,?_⟩
    funext k
    fin_cases j <;> fin_cases k <;> dsimp at hN <;>
      simp [pullProjection,axialLongLinear,axisPermutation,pullPoint] at h₀ h₁ ⊢ <;>
      field_simp [hN] at h₀ h₁ ⊢ <;>
      first | linear_combination h₀ | linear_combination h₁ | ring
  · rintro ⟨h,rfl⟩
    rw [map_add,map_smul,axialLongLinear_axis hN]
    apply Prod.ext <;> simp [pullProjection,pullPoint]

/-- The projected tangent determinant agrees exactly with the old axial
triple product. The coordinate chart introduces no crossing-sign factor. -/
theorem axialLongLinear_plane_det {N : PullSpace} {j : Fin 3} (hN : N j ≠ 0)
    (u v : PullSpace) :
    pullPlaneDet (pullProjection (axialLongLinear N j u))
      (pullProjection (axialLongLinear N j v)) = scalarTriple u v N := by
  fin_cases j <;> dsimp at hN <;>
    simp [pullPlaneDet,pullProjection,axialLongLinear,axisPermutation,pullPoint,scalarTriple] <;>
    field_simp [hN] <;> ring

theorem axialLongLinear_height_difference {N : PullSpace} {j : Fin 3} (hN : N j ≠ 0)
    (p q : PullSpace) (h : ℝ) (he : p = q+h • N) :
    axialLongLinear N j p 2-axialLongLinear N j q 2 = h := by
  rw [he,map_add,map_smul,axialLongLinear_axis hN]
  change axialLongLinear N j q 2+h*1-axialLongLinear N j q 2 = h
  ring

theorem axialLongLinear_crossing_height {N : PullSpace} {j : Fin 3} (hN : N j ≠ 0)
    (A B C D : PullSpace) (hd : AxialCross.determinant N A B C D ≠ 0) :
    axialLongLinear N j (edgePoint A B (AxialCross.first N A B C D)) 2 -
      axialLongLinear N j (edgePoint C D (AxialCross.second N A B C D)) 2 =
      AxialCross.height N A B C D :=
  axialLongLinear_height_difference hN _ _ _ (AxialCross.coordinates N A B C D hd)

end
end KnotRemanence
