import SmoothPlaneOrientation
namespace KnotRemanence.MarkedPlane
open Set Topology CompactChartMotion
open scoped ContDiff
noncomputable section

def PositiveEnd (H : AmbientIsotopy ProjectionPlane) : Prop :=
  ∀ x u v, 0 < pullPlaneDet u v →
    0 < pullPlaneDet (fderiv ℝ (H.homeomorph 1) x u) (fderiv ℝ (H.homeomorph 1) x v)

theorem PositiveEnd.trans {H G : AmbientIsotopy ProjectionPlane} (hs : SmoothEnd H) (gs : SmoothEnd G)
    (h : PositiveEnd H) (g : PositiveEnd G) : PositiveEnd (H.trans G) := by
  intro x u v sign
  have d := ((gs.1.differentiable (by simp) (H.homeomorph 1 x)).hasFDerivAt).comp x
    (hs.1.differentiable (by simp) x).hasFDerivAt
  have eq : (H.trans G).homeomorph 1 = (H.homeomorph 1).trans (G.homeomorph 1) := rfl
  rw [eq]
  change 0 < pullPlaneDet (fderiv ℝ ((G.homeomorph 1) ∘ (H.homeomorph 1)) x u) (fderiv ℝ ((G.homeomorph 1) ∘ (H.homeomorph 1)) x v)
  rw [d.fderiv]
  exact g _ _ _ (h _ _ _ sign)

theorem positive_of_supported {H : AmbientIsotopy ProjectionPlane} (hs : SmoothEnd H)
    {K : Set ProjectionPlane} (compact : IsCompact K) (sup : Supported H K) : PositiveEnd H :=
  smooth_supported_orientation H hs compact sup

end
end KnotRemanence.MarkedPlane
