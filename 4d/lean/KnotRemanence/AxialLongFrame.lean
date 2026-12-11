module

public import KnotRemanence.LongCutFrame
public import KnotRemanence.GaussAxisPairGeometry

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- An elementary shear, with an explicit ambient isotopy from the identity. -/
def coordinateShear (i j : Fin 3) (a : ℝ) (p : PullSpace) : PullSpace :=
  fun k => if k = i then p k + a*p j else p k

theorem coordinateShear_inverse {i j : Fin 3} (hij : i ≠ j) (a : ℝ) (p : PullSpace) :
    coordinateShear i j (-a) (coordinateShear i j a p) = p := by
  funext k
  by_cases h : k = i
  · subst k
    simp [coordinateShear,hij,hij.symm]
  · simp [coordinateShear,h]

theorem coordinateShear_continuous {X : Type*} [TopologicalSpace X]
    (i j : Fin 3) (a : X → ℝ) (p : X → PullSpace) (ha : Continuous a) (hp : Continuous p) :
    Continuous (fun x => coordinateShear i j (a x) (p x)) := by
  apply continuous_pi
  intro k
  by_cases h : k = i
  · simp only [coordinateShear,h,ite_true]
    exact ((continuous_apply i).comp hp).add (ha.mul ((continuous_apply j).comp hp))
  · simp only [coordinateShear,h,ite_false]
    exact (continuous_apply k).comp hp

def coordinateShearHomeomorph (i j : Fin 3) (hij : i ≠ j) (a : ℝ) : PullSpace ≃ₜ PullSpace where
  toFun := coordinateShear i j a
  invFun := coordinateShear i j (-a)
  left_inv := coordinateShear_inverse hij a
  right_inv p := by simpa only [neg_neg] using coordinateShear_inverse hij (-a) p
  continuous_toFun := coordinateShear_continuous i j _ _ continuous_const continuous_id
  continuous_invFun := coordinateShear_continuous i j _ _ continuous_const continuous_id

def coordinateShearIsotopy (i j : Fin 3) (hij : i ≠ j) (a : ℝ) : AmbientIsotopy PullSpace where
  homeomorph t := coordinateShearHomeomorph i j hij ((t:ℝ)*a)
  continuous := coordinateShear_continuous i j _ _
    ((continuous_subtype_val.comp continuous_fst).mul_const _) continuous_snd
  continuous_symm := coordinateShear_continuous i j _ _
    ((continuous_subtype_val.comp continuous_fst).mul_const _).neg continuous_snd
  start := by
    apply Homeomorph.ext
    intro p
    funext k
    simp [coordinateShearHomeomorph,coordinateShear]

def coordinateQuarterTurn (i j : Fin 3) (hij : i ≠ j) : AmbientIsotopy PullSpace :=
  (coordinateShearIsotopy i j hij (-1)).trans
    ((coordinateShearIsotopy j i hij.symm 1).trans (coordinateShearIsotopy i j hij (-1)))

def coordinateCycle : AmbientIsotopy PullSpace :=
  (coordinateQuarterTurn 2 0 (by decide)).trans (coordinateQuarterTurn 1 2 (by decide))

theorem coordinateCycle_endpoint (p : PullSpace) :
    coordinateCycle.homeomorph 1 p = pullPoint (p 2) (p 0) (p 1) := by
  funext k
  fin_cases k <;>
    simp [coordinateCycle,coordinateQuarterTurn,AmbientIsotopy.trans,
      coordinateShearIsotopy,coordinateShearHomeomorph,coordinateShear,pullPoint] <;> ring

def axisReorder (j : Fin 3) : AmbientIsotopy PullSpace :=
  if j = 0 then coordinateCycle.trans coordinateCycle
  else if j = 1 then coordinateCycle else AmbientIsotopy.refl _

def axisPermutation (j : Fin 3) (p : PullSpace) : PullSpace :=
  if j = 0 then pullPoint (p 1) (p 2) (p 0)
  else if j = 1 then pullPoint (p 2) (p 0) (p 1) else p

theorem axisReorder_endpoint (j : Fin 3) (p : PullSpace) :
    (axisReorder j).homeomorph 1 p = axisPermutation j p := by
  fin_cases j
  · change coordinateCycle.homeomorph 1 (coordinateCycle.homeomorph 1 p) = _
    rw [coordinateCycle_endpoint,coordinateCycle_endpoint]
    rfl
  · exact coordinateCycle_endpoint p
  · rfl

def axisReciprocalScale (a : ℝ) : AmbientIsotopy PullSpace :=
  (coordinateShearIsotopy 2 1 (by decide) (-a)).trans
    ((coordinateShearIsotopy 1 2 (by decide) (a⁻¹-1)).trans
      ((coordinateShearIsotopy 2 1 (by decide) 1).trans
        (coordinateShearIsotopy 1 2 (by decide) (a-1))))

theorem axisReciprocalScale_endpoint {a : ℝ} (ha : a ≠ 0) (p : PullSpace) :
    (axisReciprocalScale a).homeomorph 1 p = pullPoint (p 0) (a*p 1) (p 2/a) := by
  funext k
  fin_cases k <;>
    simp [axisReciprocalScale,AmbientIsotopy.trans,coordinateShearIsotopy,
      coordinateShearHomeomorph,coordinateShear,pullPoint] <;> field_simp <;> ring

def axisStraighten (N : PullSpace) : AmbientIsotopy PullSpace :=
  (coordinateShearIsotopy 0 2 (by decide) (-N 0/N 2)).trans
    ((coordinateShearIsotopy 1 2 (by decide) (-N 1/N 2)).trans (axisReciprocalScale (N 2)))

theorem axisStraighten_endpoint {N : PullSpace} (hN : N 2 ≠ 0) (p : PullSpace) :
    (axisStraighten N).homeomorph 1 p =
      pullPoint (p 0-(p 2/N 2)*N 0) (N 2*p 1-p 2*N 1) (p 2/N 2) := by
  change (axisReciprocalScale (N 2)).homeomorph 1
    (coordinateShear 1 2 (1*(-N 1/N 2)) (coordinateShear 0 2 (1*(-N 0/N 2)) p)) = _
  rw [axisReciprocalScale_endpoint hN]
  funext k
  fin_cases k <;> simp [coordinateShear,pullPoint] <;> field_simp <;> ring

/-- An orientation-preserving frame for any axial projection. It uses
only elementary shears, so the ambient isotopy is explicit even when N j < 0. -/
def axialLongFrame (N : PullSpace) (j : Fin 3) : AmbientIsotopy PullSpace :=
  (axisReorder j).trans (axisStraighten (axisPermutation j N))

theorem axisPermutation_height (j : Fin 3) (p : PullSpace) : axisPermutation j p 2 = p j := by
  fin_cases j <;> rfl

theorem axialLongFrame_endpoint {N : PullSpace} {j : Fin 3} (hN : N j ≠ 0) (p : PullSpace) :
    (axialLongFrame N j).homeomorph 1 p =
      let q := axisPermutation j p
      let M := axisPermutation j N
      pullPoint (q 0-(q 2/M 2)*M 0) (M 2*q 1-q 2*M 1) (q 2/M 2) := by
  change (axisStraighten (axisPermutation j N)).homeomorph 1 ((axisReorder j).homeomorph 1 p) = _
  rw [axisReorder_endpoint,axisStraighten_endpoint (by simpa only [axisPermutation_height] using hN)]

end
end KnotRemanence
