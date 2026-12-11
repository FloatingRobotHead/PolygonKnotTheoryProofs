import KnotRemanence.SmallAmbientMotion
import KnotRemanence.DescendingTransverseGerms
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.ContDiff.Operations
namespace KnotRemanence.MarkedPlane
open Set Topology
open scoped NNReal ContDiff
noncomputable section

/-- All endpoint maps and inverses produced by the given ambient motion at
time one are smooth diffeomorphisms. -/
def SmoothEnd (H : AmbientIsotopy ProjectionPlane) : Prop :=
  ContDiff ℝ ∞ (H.homeomorph 1 : ProjectionPlane → ProjectionPlane) ∧
    ContDiff ℝ ∞ ((H.homeomorph 1).symm : ProjectionPlane → ProjectionPlane)

theorem SmoothEnd.trans {H G : AmbientIsotopy ProjectionPlane} (h : SmoothEnd H) (g : SmoothEnd G) :
    SmoothEnd (H.trans G) := ⟨g.1.comp h.1,h.2.comp g.2⟩

theorem SmoothEnd.symm {H : AmbientIsotopy ProjectionPlane} (h : SmoothEnd H) : SmoothEnd H.symm :=
  ⟨h.2,h.1⟩

/-- A globally smooth displacement of Lipschitz norm less than one produces
an ambient motion with a globally smooth endpoint and inverse. The entire
isotopy is the specified straight interpolation. -/
theorem smooth_ambient_displacement (d : ProjectionPlane → ProjectionPlane) (ds : ContDiff ℝ ∞ d)
    {k : ℝ≥0} (hk : k<1) (lip : LipschitzWith k d) :
    ∃ H : AmbientIsotopy ProjectionPlane, SmoothEnd H ∧ ∀ t x, H.homeomorph t x = x + (t:ℝ) • d x := by
  have hl (t : unitInterval) : LipschitzWith k (fun x => (t:ℝ) • d x) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact ((mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)).trans
      (by simpa using (lipschitzWith_iff_norm_sub_le.mp lip x y)))
  let H := smallDisplacementAmbientIsotopy hk (fun t x => (t:ℝ) • d x)
    (continuous_fst.subtype_val.smul (ds.continuous.comp continuous_snd)) hl (by simp)
  have fEq : (H.homeomorph 1 : ProjectionPlane → ProjectionPlane) = fun x => x+d x := by
    funext x; change x+(1:ℝ) • d x = _; simp
  have hs : ContDiff ℝ ∞ (H.homeomorph 1 : ProjectionPlane → ProjectionPlane) := by
    rw [fEq]; exact contDiff_id.add ds
  have h (x : ProjectionPlane) : ‖fderiv ℝ d x‖ < 1 :=
    lt_of_le_of_lt (norm_fderiv_le_of_lipschitz ℝ lip) hk
  let U (x : ProjectionPlane) := Units.ofNearby (1 : (ProjectionPlane →L[ℝ] ProjectionPlane)ˣ)
    (1 + fderiv ℝ d x) (by simpa using h x)
  have der (x : ProjectionPlane) : HasFDerivAt (H.homeomorph 1 : ProjectionPlane → ProjectionPlane)
      (ContinuousLinearEquiv.ofUnit (U x)).toContinuousLinearMap x := by
    rw [fEq]
    change HasFDerivAt (fun z => z + d z) (ContinuousLinearMap.id ℝ _ + fderiv ℝ d x) x
    exact (hasFDerivAt_id x).add (ds.differentiable (by simp) x).hasFDerivAt
  exact ⟨H,⟨hs,(H.homeomorph 1).contDiff_symm der hs⟩,fun _ _ => rfl⟩

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.smooth_ambient_displacement
