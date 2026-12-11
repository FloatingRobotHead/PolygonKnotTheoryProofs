import TrexagonCompat
import KnotAffineTransport
import RegularOrdinarySourceFan
import Mathlib.Analysis.InnerProductSpace.Dual

namespace Trefoil
open Set
open scoped RealInnerProductSpace
noncomputable section

theorem affineKnot_deriv (K : AnalyticKnot) (E : Space ≃ᵃ[ℝ] Space) (t : ℝ) :
    deriv (affineKnot K E).curve t=E.linear (deriv K.curve t) := by
  have h := HasDerivAt.add_const (E 0)
    (E.linear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (K.analytic t trivial).differentiableAt.hasDerivAt)
  have d : HasDerivAt (E ∘ K.curve) (E.linear (deriv K.curve t)) t := by
    convert! h using 1
    funext s
    exact affine_formula E (K.curve s)
  exact d.deriv

theorem Exposed.affine {K : AnalyticKnot} {a : ℝ} (exposed : Exposed K a)
    (E : Space ≃ᵃ[ℝ] Space) : Exposed (affineKnot K E) a := by
  obtain ⟨n,tangent,support⟩ := exposed
  let covector : Space →L[ℝ] ℝ := (innerSL ℝ n).comp
    E.linear.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let normal := (InnerProductSpace.toDual ℝ Space).symm covector
  have pairing (x : Space) : ⟪normal,x⟫=⟪n,E.linear.symm x⟫ := by
    rw [←InnerProductSpace.toDual_apply_apply]
    change ((InnerProductSpace.toDual ℝ Space)
      ((InnerProductSpace.toDual ℝ Space).symm covector)) x=_
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have imagePairing (x : Space) : ⟪normal,E x⟫=⟪n,x⟫+⟪normal,E 0⟫ := by
    rw [affine_formula E x,inner_add_right,pairing,E.linear.symm_apply_apply]
  refine ⟨normal,?_,?_⟩
  · rw [affineKnot_deriv,pairing,E.linear.symm_apply_apply]
    exact tangent
  · intro s different
    have oldDifferent : K.curve s ≠ K.curve a := fun eq => different (congrArg E eq)
    change ⟪normal,E (K.curve s)⟫ < ⟪normal,E (K.curve a)⟫
    rw [imagePairing (K.curve s),imagePairing (K.curve a)]
    exact add_lt_add_left (support s oldDifferent) _

theorem Cone.ordinary_source_fan_in_frame {K : AnalyticKnot} {a t p : ℝ}
    (E : Space ≃ᵃ[ℝ] Space)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (anchor : E (K.curve a)=0) (exposed : Exposed K a)
    (terminal : Cone.LateralHit (affineKnot K E) t 1 p) :
    ∃ F : Slide.SourceFan (affineKnot K E) a t,
      0 < deriv F.h t ∧ AnalyticAt ℝ F.V (F.h t) :=
  Cone.ordinary_source_fan ha ht anchor (exposed.affine E) terminal

end
end Trefoil
