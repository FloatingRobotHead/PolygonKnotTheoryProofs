module

public import KnotRemanence.LongCutInversion
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
namespace KnotRemanence
noncomputable section

def cutPlaneRadiusSq (p : ProjectionPlane) : ℝ := p.1^2+p.2^2

def cutPlaneTangent (p u : ProjectionPlane) : ProjectionPlane :=
  let r := cutPlaneRadiusSq p
  let dr := 2*(p.1*u.1+p.2*u.2)
  ((-u.1*r+p.1*dr)/r^2,(u.2*r-p.2*dr)/r^2)

theorem cutPlanarMap_hasDerivAt {g : ℝ → ProjectionPlane} {t : ℝ}
    {u : ProjectionPlane}
    (h₁ : HasDerivAt (fun s => (g s).1) u.1 t)
    (h₂ : HasDerivAt (fun s => (g s).2) u.2 t)
    (hne : cutPlaneRadiusSq (g t) ≠ 0) :
    HasDerivAt (fun s => cutPlanarMap (g s)) (cutPlaneTangent (g t) u) t := by
  have hr : HasDerivAt (fun s => cutPlaneRadiusSq (g s))
      (2*((g t).1*u.1+(g t).2*u.2)) t := by
    convert (h₁.pow 2).add (h₂.pow 2) using 1
    · rfl
    · norm_num
      ring
  have hx := h₁.neg.div hr hne
  have hy := h₂.div hr hne
  have hx' : HasDerivAt (fun s => (cutPlanarMap (g s)).1) (cutPlaneTangent (g t) u).1 t := by
    convert hx using 1
    · rfl
    · simp [cutPlaneTangent,cutPlaneRadiusSq]
  exact hx'.prodMk hy

/-- The inversion and reflection together preserve the orientation of
every regular ordered pair of projected tangents. -/
theorem cutPlaneTangent_det (p u v : ProjectionPlane) (h : cutPlaneRadiusSq p ≠ 0) :
    pullPlaneDet (cutPlaneTangent p u) (cutPlaneTangent p v) =
      pullPlaneDet u v / cutPlaneRadiusSq p ^ 2 := by
  obtain ⟨x,y⟩ := p
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  change x^2+y^2 ≠ 0 at h
  simp only [cutPlaneTangent,cutPlaneRadiusSq,pullPlaneDet]
  field_simp
  ring

theorem cutPlaneTangent_det_sign (p u v : ProjectionPlane) (h : cutPlaneRadiusSq p ≠ 0) :
    (0 < pullPlaneDet (cutPlaneTangent p u) (cutPlaneTangent p v) ↔ 0 < pullPlaneDet u v) ∧
      (pullPlaneDet (cutPlaneTangent p u) (cutPlaneTangent p v) = 0 ↔ pullPlaneDet u v = 0) := by
  rw [cutPlaneTangent_det _ _ _ h]
  have hp : 0 < cutPlaneRadiusSq p^2 := sq_pos_of_ne_zero h
  exact ⟨by rw [div_pos_iff_of_pos_right hp],by simp [ne_of_gt hp]⟩

end
end KnotRemanence
