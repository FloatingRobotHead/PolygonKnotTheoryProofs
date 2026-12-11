module

public import KnotRemanence.RegularLevelDimension
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

def vectorFiberDerivative {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : (Y × Z) →L[ℝ] Z) : Z →L[ℝ] Z :=
  D.comp (ContinuousLinearMap.inr ℝ Y Z)

theorem linear_vector_product_split {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : (Y × Z) →L[ℝ] Z) (y : Y) (z : Z) :
    D (y, z) = D (y, 0) + vectorFiberDerivative D z := by
  have hp : (y, z) = (y, 0) + (0, z) := by simp
  rw [hp, map_add]
  rfl

def vectorAugmentEquiv {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : (Y × Z) →L[ℝ] Z) (e : Z ≃L[ℝ] Z)
    (he : (e : Z →L[ℝ] Z) = vectorFiberDerivative D) : (Y × Z) ≃L[ℝ] (Z × Y) where
  toFun p := (D p, p.1)
  invFun q := (q.2, e.symm (q.1 - D (q.2, 0)))
  left_inv p := by
    rcases p with ⟨y, z⟩
    apply Prod.ext
    · rfl
    · change e.symm (D (y, z) - D (y, 0)) = z
      rw [linear_vector_product_split, add_sub_cancel_left, ← he]
      exact e.symm_apply_apply z
  right_inv q := by
    rcases q with ⟨z, y⟩
    apply Prod.ext
    · change D (y, e.symm (z - D (y, 0))) = z
      rw [linear_vector_product_split, ← he]
      change D (y, 0) + e (e.symm (z - D (y, 0))) = z
      rw [e.apply_symm_apply]
      abel
    · rfl
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp
  continuous_toFun := D.continuous.prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk (e.symm.continuous.comp
    (continuous_fst.sub (D.continuous.comp (continuous_snd.prodMk continuous_const))))

theorem vectorAugmentEquiv_apply {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : (Y × Z) →L[ℝ] Z) (e : Z ≃L[ℝ] Z)
    (he : (e : Z →L[ℝ] Z) = vectorFiberDerivative D) (p : Y × Z) :
    vectorAugmentEquiv D e he p = (D p, p.1) := rfl

theorem regular_vector_fiber_zero_dimH_le {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [SecondCountableTopology Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [SecondCountableTopology Z]
    (F : (Y × Z) → Z) (S : Set (Y × Z))
    (hz : ∀ p ∈ S, F p = 0) (ha : ∀ p ∈ S, AnalyticAt ℝ F p)
    (hd : ∀ p ∈ S, (vectorFiberDerivative (fderiv ℝ F p)).det ≠ 0) :
    dimH S ≤ Module.finrank ℝ Y := by
  apply regular_level_dimH_le S (fun p => (F p, p.1)) hz
  intro p hp
  let D := fderiv ℝ F p
  let e := (vectorFiberDerivative D).toContinuousLinearEquivOfDetNeZero (hd p hp)
  have he : (e : Z →L[ℝ] Z) = vectorFiberDerivative D :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  exact ⟨vectorAugmentEquiv D e he, (ha p hp).hasStrictFDerivAt.prodMk hasStrictFDerivAt_fst⟩

end
end KnotRemanence
