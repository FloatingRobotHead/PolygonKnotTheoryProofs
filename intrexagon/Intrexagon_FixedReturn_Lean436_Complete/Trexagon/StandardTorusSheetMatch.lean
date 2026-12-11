import TrexagonCompat
import StandardTorusRadialMatch

namespace Trefoil.Diagram.StandardMatch
open Set Real Trefoil.OneHole.Extraction.SideDiagram
noncomputable section

noncomputable def angularRay (t : ℝ) : Plane := (cos (2*t),sin (2*t))

theorem angularRay_nonzero (t : ℝ) : angularRay t ≠ 0 := by
  intro z
  have c : cos (2*t)=0 := congrArg Prod.fst z
  have s : sin (2*t)=0 := congrArg Prod.snd z
  have eq := cos_sq_add_sin_sq (2*t)
  rw [c,s] at eq
  norm_num at eq

private theorem unalign_len (t : ℝ) : alignedLength (unalignCentered (angularRay t))=1 := by
  simp [alignedLength,align_unalign,angularRay,cos_sq_add_sin_sq]

theorem angular_unitX (t : ℝ) : unitX (unalignCentered (angularRay t))=cos (2*t) := by
  rw [unitX,unalign_len,align_unalign,div_one]; rfl

theorem alignCentered_smul (a : ℝ) (p : Plane) : alignCentered (a • p)=a • alignCentered p := by
  apply Prod.ext <;> dsimp [alignCentered] <;> ring

private theorem profile_scale (d : Plane) {k : ℝ} (kp : 0<k) :
    triangularRadius (k • d)=k⁻¹*triangularRadius d ∧
    pentagonalRadius (k • d)=k⁻¹*pentagonalRadius d ∧
    torusInnerRadius (k • d)=k⁻¹*torusInnerRadius d ∧
    torusOuterRadius (k • d)=k⁻¹*torusOuterRadius d := by
  have len : alignedLength (k • unalignCentered d) = k*alignedLength (unalignCentered d) := by
    unfold alignedLength; rw [alignCentered_smul]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,←mul_add]
    rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs, abs_of_pos kp]
  have ux : unitX (k • unalignCentered d) = unitX (unalignCentered d) := by
    unfold unitX; rw [len,alignCentered_smul,Prod.smul_fst,smul_eq_mul,mul_div_mul_left _ _ kp.ne']
  unfold triangularRadius pentagonalRadius torusInnerRadius torusOuterRadius
  rw [unalign_smul,(gauges_smul _ kp.le).1,(gauges_smul _ kp.le).2,len,ux]
  simp only [mul_inv_rev,div_eq_mul_inv]
  constructor <;> (try constructor) <;> (try constructor) <;> ring

private theorem all_ray_marks (F : Plane → Plane)
    (maps : ∀ p : Plane, ‖p‖=1 →
      F ((min (triangularRadius p) (pentagonalRadius p)) • p)=torusInnerRadius p • p ∧
      F ((max (triangularRadius p) (pentagonalRadius p)) • p)=torusOuterRadius p • p)
    {v : Plane} (vn : v≠0) :
      F ((min (triangularRadius v) (pentagonalRadius v)) • v)=torusInnerRadius v • v ∧
      F ((max (triangularRadius v) (pentagonalRadius v)) • v)=torusOuterRadius v • v := by
  let k := ‖v‖⁻¹
  have kp : 0<k := inv_pos.mpr (norm_pos_iff.mpr vn)
  have hu : ‖k • v‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos kp]; exact inv_mul_cancel₀ (norm_pos_iff.mpr vn).ne'
  have eq := maps _ hu
  obtain ⟨a,b,c,d⟩ := profile_scale v kp
  rw [a,b,c,d,←mul_min_of_nonneg _ _ (inv_pos.mpr kp).le,←mul_max_of_nonneg _ _ (inv_pos.mpr kp).le] at eq
  have cancel (x : ℝ) : (k⁻¹*x) • k • v=x • v := by rw [smul_smul,show (k⁻¹*x)*k=x by field_simp]
  simpa only [cancel] using! eq

private theorem torus_parameters (t : ℝ) :
    torusInnerRadius (angularRay t)=2-|cos (3*t)| ∧
    torusOuterRadius (angularRay t)=2+|cos (3*t)| := by
  simp [torusInnerRadius,torusOuterRadius,angular_unitX,unalign_len,radiusGap_cos]

private theorem tri_is_outer (t : ℝ) :
    pentagonalRadius (angularRay t)<triangularRadius (angularRay t) ↔ 1/2<cos (2*t) := by
  let p := unalignCentered (angularRay t)
  have pn : p≠0 := unalign_nonzero (angularRay_nonzero t)
  have g := gauges_pos pn
  change (pentagonGauge p)⁻¹ < (triangleGauge p)⁻¹ ↔ _
  rw [inv_lt_inv₀ g.2 g.1, gauge_order, ←in_positive_wedge pn,angular_unitX]

theorem matched_torus_sheets :
    ∃ F : Plane → Plane, (∀ S : Set Space, AmbientIsotopic S
        ((fun p => liftPoint (F (planar p)) (p 2)) '' S)) ∧
      (∀ t : ℝ, 0≤cos t → F (alignCentered ((triangleGauge (unalignCentered (angularRay t)))⁻¹ •
        unalignCentered (angularRay t)))=torusScreen t) ∧
      (∀ t : ℝ, cos t≤0 → F (alignCentered ((pentagonGauge (unalignCentered (angularRay t)))⁻¹ •
        unalignCentered (angularRay t)))=torusScreen t) := by
  obtain ⟨F,ambient,marks⟩ := aligned_radial_match
  have both (t : ℝ) (ct : 0≤cos t) :
      F (triangularRadius (angularRay t) • angularRay t)=torusScreen t ∧
      F (pentagonalRadius (angularRay t) • angularRay t)=torusScreen (t-π) := by
    have m := all_ray_marks F marks (angularRay_nonzero t)
    obtain ⟨mi,mx⟩ := torus_parameters t
    have c3 : cos (3*t)=(2*cos (2*t)-1)*cos t := by rw [cos_two_mul,cos_three_mul]; ring
    have flip : cos (3*(t-π))= -cos (3*t) := by
      rw [show 3*(t-π)=(3*t-π)-2*π by ring,cos_sub_two_pi,cos_sub_pi]
    have ray : angularRay (t-π)=angularRay t := by
      simp [angularRay,show 2*(t-π)=2*t-2*π by ring]
    have angle (u : ℝ) : torusScreen u=(2+cos (3*u)) • angularRay u := rfl
    rw [angle,angle,ray,flip]
    rw [mi,mx] at m
    by_cases outer : 1/2<cos (2*t)
    · have lt := (tri_is_outer t).mpr outer
      rw [min_eq_right lt.le,max_eq_left lt.le,
        abs_of_nonneg (show 0≤cos (3*t) by rw [c3]; exact mul_nonneg (by linarith) ct)] at m
      exact ⟨m.2,by simpa [sub_eq_add_neg] using! m.1⟩
    · have le := le_of_not_gt (fun h => outer ((tri_is_outer t).mp h))
      rw [min_eq_left le,max_eq_right le,
        abs_of_nonpos (show cos (3*t)≤0 by rw [c3]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ct)] at m
      exact ⟨by simpa using! m.1,m.2⟩
  refine ⟨F,ambient,?_,?_⟩
  · intro t ct; rw [alignCentered_smul,align_unalign]; exact (both t ct).1
  · intro t ct
    have cp : 0≤cos (t+π) := by rw [cos_add_pi]; linarith
    have m := (both (t+π) cp).2
    have rr : angularRay (t+π)=angularRay t := by
      simp [angularRay,show 2*(t+π)=2*t+2*π by ring]
    rw [rr,add_sub_cancel_right] at m
    rw [alignCentered_smul,align_unalign]; exact m

end
end Trefoil.Diagram.StandardMatch
