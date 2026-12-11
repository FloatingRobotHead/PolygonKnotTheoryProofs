module

public import KnotRemanence.AnalyticEvents
public import KnotRemanence.Geometry
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace KnotRemanence
noncomputable section

def threeRemainingIndices : Fin 3 ≃ {i : Fin 4 // i ≠ 0} where
  toFun j := ⟨j.succ, by simp⟩
  invFun i := ⟨i.val.val - 1, by
    have h₁ := i.val.isLt
    have h₂ : i.val.val ≠ 0 := by intro h; exact i.property (Fin.ext h)
    omega⟩
  left_inv j := by apply Fin.ext; simp
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have h₂ : i.val.val ≠ 0 := by intro h; exact i.property (Fin.ext h)
    simp only [Fin.val_succ]
    omega

theorem nonzero_volume_affineIndependent (p : Fin 4 → Fin 3 → ℝ)
    (hv : scalarTriple (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) ≠ 0) :
    AffineIndependent ℝ p := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => p i.succ j - p 0 j
  have heq : M.det = scalarTriple (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) := by
    rw [Matrix.det_fin_three]
    simp only [M, scalarTriple, Pi.sub_apply,
      show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
    ring
  have hM : M.det ≠ 0 := by rwa [heq]
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hM
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
  apply (linearIndependent_equiv threeRemainingIndices).mp
  exact hli

/-- Actual edge intersections force a zero of the analytic volume function. -/
theorem intersecting_edges_zero_volume (p : Fin 4 → Fin 3 → ℝ) (z : Fin 3 → ℝ)
    (h₁ : z ∈ segment ℝ (p 0) (p 1)) (h₂ : z ∈ segment ℝ (p 2) (p 3)) :
    scalarTriple (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) = 0 := by
  by_contra hv
  exact crossing_forces_affine_dependence p z h₁ h₂ (nonzero_volume_affineIndependent p hv)

theorem moving_edges_disjoint_outside_events {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (u v : Fin n → ℝ) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hout : t ∉ exceptionalTimes γ u v) (q : Fin 4 → Fin n) (hq : Function.Injective q) :
    Disjoint
      (segment ℝ (γ (interpolateParameters u v t (q 0))) (γ (interpolateParameters u v t (q 1))))
      (segment ℝ (γ (interpolateParameters u v t (q 2))) (γ (interpolateParameters u v t (q 3)))) := by
  apply four_point_edges_disjoint (fun k => γ (interpolateParameters u v t (q k)))
  apply nonzero_volume_affineIndependent
  intro hz
  exact hout ⟨ht, q, hq, hz⟩

/-- The set of times at which any two segments with four distinct selected
endpoints meet is finite. No transversality is asserted. -/
theorem actual_intersection_times_finite {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (u v : Fin n → ℝ)
    (hstart : ∀ q : Fin 4 → Fin n, Function.Injective q → movingVolume γ u v q 0 ≠ 0) :
    {t ∈ Set.Icc (0 : ℝ) 1 | ∃ q : Fin 4 → Fin n, Function.Injective q ∧
      ∃ z, z ∈ segment ℝ (γ (interpolateParameters u v t (q 0)))
        (γ (interpolateParameters u v t (q 1))) ∧
      z ∈ segment ℝ (γ (interpolateParameters u v t (q 2)))
        (γ (interpolateParameters u v t (q 3)))}.Finite := by
  apply (exceptionalTimes_finite γ hγ u v hstart).subset
  rintro t ⟨ht, q, hq, z, h₁, h₂⟩
  exact ⟨ht, q, hq, intersecting_edges_zero_volume
    (fun k => γ (interpolateParameters u v t (q k))) z h₁ h₂⟩

end
end KnotRemanence
