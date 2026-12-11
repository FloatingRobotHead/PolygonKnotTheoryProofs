import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Changing the return: projective convexity

This module proves the convexity step in the changing-return argument.
A radial projection from a fixed center, in a half-space of positive depth,
sends a proper affine combination to a proper convex combination. Consequently,
if the projected direction of the first endpoint is interior to a convex set,
then so is the projected direction of every point strictly between the endpoints.
The conclusion remains valid after a sufficiently small move of that point.

These lemmas concern actual points and convex hulls. They do not assume the
intrexagon theorem or any implication from a knot obstruction.
-/

namespace Intrexagon.ContactOrder

open Set Filter
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Projection from `D` in the chart with positive linear depth `ρ`. -/
def radialProjection (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) (D X : E) : F :=
  (ρ (X - D))⁻¹ • P (X - D)

/-- The depth of an affine combination is the corresponding affine combination
of the two endpoint depths. -/
theorem depth_affineCombination (ρ : E →L[ℝ] ℝ) (D A Q : E) (t : ℝ) :
    ρ ((1-t) • A + t • Q - D) =
      (1-t) * ρ (A-D) + t * ρ (Q-D) := by
  have h : (1-t) • A + t • Q - D = (1-t) • (A-D) + t • (Q-D) := by module
  rw [h, map_add, map_smul, map_smul]
  rfl

/-- Every interior point of a segment with positive endpoint depths has
positive depth. -/
theorem depth_affineCombination_pos (ρ : E →L[ℝ] ℝ) {D A Q : E} {t : ℝ}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < ρ ((1-t) • A + t • Q - D) := by
  rw [depth_affineCombination]
  exact add_pos (mul_pos (sub_pos.mpr ht.2) hA) (mul_pos ht.1 hQ)

/-- The exact two positive weights supplied by a change of radial center. -/
theorem radial_weights (ρ : E →L[ℝ] ℝ) {D A Q : E} {t : ℝ}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1) :
    let d := ρ ((1-t) • A + t • Q - D)
    0 < (1-t) * ρ (A-D) / d ∧
    0 < t * ρ (Q-D) / d ∧
    (1-t) * ρ (A-D) / d + t * ρ (Q-D) / d = 1 := by
  dsimp only
  have hd := depth_affineCombination_pos ρ hA hQ ht
  refine ⟨div_pos (mul_pos (sub_pos.mpr ht.2) hA) hd,
    div_pos (mul_pos ht.1 hQ) hd, ?_⟩
  rw [← add_div, ← depth_affineCombination]
  exact div_self hd.ne'

/-- Positive radial projection preserves a segment with its exact projective
weights. The statement holds in any real normed vector spaces. -/
theorem radialProjection_affineCombination
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q : E} {t : ℝ}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1) :
    radialProjection ρ P D ((1-t) • A + t • Q) =
      ((1-t) * ρ (A-D) / ρ ((1-t) • A + t • Q-D)) • radialProjection ρ P D A +
      (t * ρ (Q-D) / ρ ((1-t) • A + t • Q-D)) • radialProjection ρ P D Q := by
  have hd := depth_affineCombination_pos ρ hA hQ ht
  have centered : (1-t) • A + t • Q - D = (1-t) • (A-D) + t • (Q-D) := by module
  have left : ((1-t) * ρ (A-D) / ρ ((1-t) • A + t • Q-D)) * (ρ (A-D))⁻¹ =
      (ρ ((1-t) • A + t • Q-D))⁻¹ * (1-t) := by
    field_simp
  have right : (t * ρ (Q-D) / ρ ((1-t) • A + t • Q-D)) * (ρ (Q-D))⁻¹ =
      (ρ ((1-t) • A + t • Q-D))⁻¹ * t := by
    field_simp
  unfold radialProjection
  rw [map_sub]
  rw [show P ((1-t) • A + t • Q) - P D =
      (1-t) • P (A-D) + t • P (Q-D) by
    rw [← map_sub, centered, map_add, map_smul, map_smul]]
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, left, right]

/-- The direction of a point strictly between `A` and `Q` is interior to any
convex set that contains the direction of `Q` and contains that of `A` in its
interior. This is the central geometric step when the return center changes. -/
theorem change_return_mem_interior
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q : E} {t : ℝ} {H : Set F}
    (hH : Convex ℝ H) (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D))
    (ht : t ∈ Ioo (0:ℝ) 1)
    (inside : radialProjection ρ P D A ∈ interior H)
    (mem : radialProjection ρ P D Q ∈ H) :
    radialProjection ρ P D ((1-t) • A + t • Q) ∈ interior H := by
  rw [radialProjection_affineCombination ρ P hA hQ ht]
  obtain ⟨ha, hb, hs⟩ := radial_weights ρ hA hQ ht
  exact hH.combo_interior_self_mem_interior inside mem ha hb.le hs

/-- The preceding statement specialized to the convex hull of projected
original points. -/
theorem change_return_mem_hull_interior
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q : E} {t : ℝ} {S : Set E}
    (hA : 0 < ρ (A-D)) (hQ : 0 < ρ (Q-D)) (ht : t ∈ Ioo (0:ℝ) 1)
    (inside : radialProjection ρ P D A ∈
      interior (convexHull ℝ (radialProjection ρ P D '' S))) (mem : Q ∈ S) :
    radialProjection ρ P D ((1-t) • A + t • Q) ∈
      interior (convexHull ℝ (radialProjection ρ P D '' S)) := by
  apply change_return_mem_interior ρ P (convex_convexHull ℝ _) hA hQ ht inside
  exact subset_convexHull ℝ _ (mem_image_of_mem _ mem)

/-- Projection is continuous at every point of positive depth. -/
theorem continuousAt_radialProjection
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D X : E} (hX : 0 < ρ (X-D)) :
    ContinuousAt (radialProjection ρ P D) X := by
  unfold radialProjection
  exact ((ρ.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).inv₀ hX.ne').smul
    (P.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))

/-- Interior hull membership persists while the terminal point moves. -/
theorem eventually_radialProjection_mem_interior
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D X : E} {H : Set F}
    (hX : 0 < ρ (X-D)) (inside : radialProjection ρ P D X ∈ interior H) :
    ∀ᶠ Y in 𝓝 X, 0 < ρ (Y-D) ∧ radialProjection ρ P D Y ∈ interior H := by
  have positive : ∀ᶠ Y in 𝓝 X, 0 < ρ (Y-D) :=
    (ρ.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)).eventually
      (Ioi_mem_nhds hX)
  exact positive.and ((continuousAt_radialProjection ρ P hX).eventually
    (isOpen_interior.mem_nhds inside))

/-- The same perturbation of the return endpoint preserves two hull conditions
at once. This allows a subsequent finite-center avoidance choice. -/
theorem change_return_two_hulls_persist
    (ρ : E →L[ℝ] ℝ) (P : E →L[ℝ] F) {D A Q₁ Q₂ X : E} {t₁ t₂ : ℝ}
    {S₁ S₂ : Set E}
    (hA : 0 < ρ (A-D)) (hQ₁ : 0 < ρ (Q₁-D)) (hQ₂ : 0 < ρ (Q₂-D))
    (ht₁ : t₁ ∈ Ioo (0:ℝ) 1) (ht₂ : t₂ ∈ Ioo (0:ℝ) 1)
    (eq₁ : X = (1-t₁) • A + t₁ • Q₁) (eq₂ : X = (1-t₂) • A + t₂ • Q₂)
    (inside₁ : radialProjection ρ P D A ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₁)))
    (inside₂ : radialProjection ρ P D A ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₂)))
    (mem₁ : Q₁ ∈ S₁) (mem₂ : Q₂ ∈ S₂) :
    ∀ᶠ Y in 𝓝 X, 0 < ρ (Y-D) ∧
      radialProjection ρ P D Y ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₁)) ∧
      radialProjection ρ P D Y ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₂)) := by
  have positive : 0 < ρ (X-D) := eq₁ ▸ depth_affineCombination_pos ρ hA hQ₁ ht₁
  have first : radialProjection ρ P D X ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₁)) := by
    rw [eq₁]
    exact change_return_mem_hull_interior ρ P hA hQ₁ ht₁ inside₁ mem₁
  have second : radialProjection ρ P D X ∈ interior (convexHull ℝ (radialProjection ρ P D '' S₂)) := by
    rw [eq₂]
    exact change_return_mem_hull_interior ρ P hA hQ₂ ht₂ inside₂ mem₂
  filter_upwards [eventually_radialProjection_mem_interior ρ P positive first,
    eventually_radialProjection_mem_interior ρ P positive second] with Y h₁ h₂
  exact ⟨h₁.1, h₁.2, h₂.2⟩

end
end Intrexagon.ContactOrder
