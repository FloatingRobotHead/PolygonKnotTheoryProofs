import TrexagonCompat
import RegressionSourceNormalForm
import SourceGermNormalization
import FocusCasesOriginalFrame

namespace Trefoil.OneHole.Extraction.RegressionHit
open Set Filter Cone FocusCases PhysicalWall
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {K : AnalyticKnot} {a t : ℝ} {R : FullLineTracking K a t}

theorem normal_return_point (G : RegressionHit R) (z : ℝ) :
    G.sourceFrame (edge (K.curve a) (K.curve t) z)=toSpace (-G.c a*z/G.z,0,0) := by
  have focalDelta : K.curve G.u-K.curve a= -G.c a • deriv K.curve G.u := by
    rw [G.anchor_on_tangent]
    module
  have hitDelta : K.curve G.u-K.curve a=G.z • (K.curve t-K.curve a) := by
    rw [G.onLine]
    unfold edge
    module
  have endpointDelta : K.curve t-K.curve a=(-G.c a/G.z) • deriv K.curve G.u := by
    apply (smul_right_injective Space G.offAnchor)
    change G.z • (K.curve t-K.curve a)=G.z • ((-G.c a/G.z) • deriv K.curve G.u)
    rw [←hitDelta,focalDelta,smul_smul]
    congr 1
    field_simp [G.offAnchor] <;> ring
  have delta : edge (K.curve a) (K.curve t) z-K.curve a=z • (K.curve t-K.curve a) := by
    unfold edge
    module
  rw [sourceFrame,focalNormalFrame_apply,delta,endpointDelta,map_smul,map_smul,G.frame.tangent]
  ext j
  fin_cases j <;> norm_num [toSpace,Pi.smul_apply,Matrix.cons_val_two]
  ring

theorem axis_source_germ (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    {u x : ℝ} (point : G.normalKnot.curve u=toSpace (x,0,0)) (notFocus : x≠ -G.c a) :
    Nonempty (LateralHit G.normalKnot u x (-G.c a)) := by
  let z := x*G.z/(-G.c a)
  have coordinate : -G.c a*z/G.z=x := by
    dsimp [z]
    field_simp [G.nonzero,G.offAnchor]
  have hit : K.curve u=edge (K.curve a) (K.curve t) z := by
    apply G.sourceFrame.injective
    rw [G.normal_return_point,coordinate]
    exact point
  have different : z≠G.z := by
    intro same
    apply notFocus
    rw [←coordinate,same]
    exact mul_div_cancel_right₀ _ G.offAnchor
  simpa only [coordinate] using! (G.classified_source_germs D).2.2 u z hit different

noncomputable def unitFrame (G : RegressionHit R) : Space ≃ᵃ[ℝ] Space :=
  G.sourceFrame.trans (longitudinalFrame (-G.c a) (neg_ne_zero.mpr G.nonzero))

noncomputable def unitKnot (G : RegressionHit R) : AnalyticKnot := affineKnot K G.unitFrame

theorem endpoint_geometry (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (terminal : G.u=t) : Nonempty (FocalEndpointGeometry G.unitKnot a t) := by
  let p := -G.c a
  have pn : p≠0 := neg_ne_zero.mpr G.nonzero
  let J := affineKnot G.normalKnot (longitudinalFrame p pn)
  have equality : J=G.unitKnot := affineKnot_trans K G.sourceFrame (longitudinalFrame p pn)
  rw [←equality]
  obtain ⟨anchor⟩ := G.anchor_source_germ
  obtain ⟨focus⟩ := G.focal_source_germ
  have anchorJ : LateralHit J a 0 1 := by
    simpa only [p,zero_div,div_self pn] using! anchor.longitudinal_normalized p pn
  have focusJ : FocalHit J t 1 := by
    simpa only [terminal,p,div_self pn] using! focus.longitudinal_normalized p pn
  refine ⟨⟨1,zero_lt_one,anchorJ,focusJ,?_⟩⟩
  intro s x _ hx point
  have oldPoint : G.normalKnot.curve s=toSpace (p*x,0,0) := by
    apply (longitudinalFrame p pn).injective
    rw [longitudinalFrame_axis,mul_div_cancel_left₀ x pn]
    exact point
  have notFocus : p*x≠ -G.c a := by
    intro same
    have eq : p*x=p*1 := by simpa only [mul_one] using! same
    exact hx.2.ne (mul_left_cancel₀ pn eq)
  obtain ⟨ordinary⟩ := G.axis_source_germ D oldPoint notFocus
  exact ⟨by simpa only [p,mul_div_cancel_left₀ x pn,div_self pn] using!
    ordinary.longitudinal_normalized p pn⟩

theorem endpoint_alignment_original (D : ContactRuling K a t)
    (G : RegressionHit D.tracking) (terminal : G.u=t)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1))
    (noHexagon : ¬HasTrefoilHexagon K) :
    Aligned (source K a t) (axis K a t) := by
  obtain ⟨geometry⟩ := G.endpoint_geometry D terminal
  exact geometry.aligned_original ha ht noHexagon

end
end Trefoil.OneHole.Extraction.RegressionHit
