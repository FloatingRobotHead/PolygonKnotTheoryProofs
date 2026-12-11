import ActualPullShadow
import PullSignRule
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology GPVPositionedWord.PullRule
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

theorem jac_ratio_positive {p q : Plane} (hp : p ∈ E.box B.width) (hq : q ∈ E.box B.width) :
    0 < jac B.chart p / jac B.chart q := by
  have cont : Continuous (jac B.chart) := by
    have hf := B.smooth.continuous_fderiv (by simp)
    unfold jac pullPlaneDet
    fun_prop
  have conn : IsPreconnected (E.box B.width) := isPreconnected_Icc.prod isPreconnected_Icc
  have nochange {a b : Plane} (ha : a ∈ E.box B.width) (hb : b ∈ E.box B.width)
      (h : jac B.chart a ≤ 0) (g : 0 ≤ jac B.chart b) : False := by
    obtain ⟨p,hp,zero⟩ := conn.intermediate_value ha hb cont.continuousOn ⟨h,g⟩
    exact B.nondegenerate p (B.inside hp) zero
  rcases lt_or_gt_of_ne (B.nondegenerate p (B.inside hp)) with hp'|hp' <;>
    rcases lt_or_gt_of_ne (B.nondegenerate q (B.inside hq)) with hq'|hq'
  · exact div_pos_of_neg_of_neg hp' hq'
  · exact (nochange hp hq hp'.le hq'.le).elim
  · exact (nochange hq hp hq'.le hp'.le).elim
  · exact div_pos hp' hq'

theorem source_pivot_det :
    pullPlaneDet (deriv S.curve E.a) (deriv S.curve E.remote) = jac B.chart (E.a,0) := by
  let v := fun u : ℝ => (E.a,u)
  have d : HasDerivAt ((B.chart : Plane → Plane) ∘ v) (fderiv ℝ B.chart (E.a,0) (0,1)) 0 :=
    ((B.smooth.differentiable (by simp) (E.a,0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 E.a).prodMk (hasDerivAt_id 0)))
  have eq : (B.chart : Plane → Plane) ∘ v = (fun u : ℝ => S.curve (E.remote+u)) := funext B.left
  rw [eq] at d
  have d1 : HasDerivAt (fun u : ℝ => E.remote+u) 1 0 := (hasDerivAt_id (0:ℝ)).const_add E.remote
  have s := (S.smooth.differentiable (by simp) E.remote).hasDerivAt.scomp_of_eq 0 d1 (add_zero _).symm
  rw [axis_deriv B]
  apply congrArg (pullPlaneDet _)
  simpa using s.unique d

theorem source_chord_det :
    pullPlaneDet (deriv S.curve E.b) (deriv S.curve E.other) = jac B.chart (E.b,0)*B.k := by
  have d := right_deriv B 0
  rw [mul_zero,add_zero] at d
  rw [axis_deriv B,d]
  unfold jac pullPlaneDet
  change _*(B.k*_)-_*(B.k*_)=_
  ring

def tangentDet (f : ℝ → Plane) (s t : ℝ) := pullPlaneDet (deriv f s) (deriv f t)

private theorem rescale_bit {a k : ℝ} (hk : 0<k) : decide (0<a*k) = decide (0<a) := by
  simp only [mul_pos_iff_of_pos_right hk]

/-- The prescribed signed split rule on the actual source and target tangent
vectors. Z is the signed height gap from moving to stationary branch. -/
theorem geometric_sign_rule {ρ Z : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) (hz : Z≠0) :
    let D := tangentDet (pulled B L ρ)
    let signedFresh := fun u => decide (0<Z*D (E.remote+u) (E.other+B.k*u))
    let pivot := decide (0 < -Z*tangentDet S.curve E.a E.remote)
    let chord := decide (0 < tangentDet S.curve E.b E.other)
    firstSign (decide (0<Z)) chord = signedFresh (-(ρ/2)) ∧
    secondSign (decide (0<Z)) chord = signedFresh (ρ/2) ∧
    sameOrder (decide (0<Z)) pivot chord = decide (E.other+B.k*(-(ρ/2)) < E.other+B.k*(ρ/2)) ∧
    pivot = decide (0 < -Z*D (L.f (1/16)) E.remote) := by
  dsimp only [tangentDet]
  simp only [fresh_transversality B L hr hw hs (u:= -(ρ/2)) (Or.inl rfl),fresh_transversality B L hr hw hs (u:=ρ/2) (Or.inr rfl),
    pivot_transversality B L hr hw hs,source_pivot_det B,source_chord_det B]
  let J := jac B.chart (E.a,0)
  have ha : (E.a,(0:ℝ)) ∈ E.box B.width := ⟨⟨by linarith [B.positive],by linarith [B.positive,E.before]⟩,⟨by linarith [B.positive],B.positive.le⟩⟩
  have hj : J≠0 := B.nondegenerate _ (B.inside ha)
  have k0 : B.k≠0 := by rcases B.sign with h|h <;> rw [h] <;> norm_num
  have gain {x : Plane} (hx : x ∈ E.box B.width) : ∃ k : ℝ, 0<k ∧ jac B.chart x = J*k := by
    refine ⟨_,jac_ratio_positive B hx ha,?_⟩
    change _ = J*(_/J)
    field_simp
  have hy (u : ℝ) (small : |u|≤B.width) : (E.b,u) ∈ E.box B.width :=
    ⟨⟨by linarith [B.positive,E.before],by linarith [B.positive]⟩,abs_le.mp small⟩
  have hn : |-(ρ/2)|≤B.width := by rw [abs_neg,abs_of_nonneg (by positivity)]; linarith
  have hp : |ρ/2|≤B.width := by rw [abs_of_nonneg (by positivity)]; linarith
  have hc := in_box B L (ρ:=ρ) (u:=0) (by simpa using B.positive.le)
  rw [pushed_center] at hc
  obtain ⟨kn,pn,en⟩ := gain (hy _ hn)
  obtain ⟨kp,pp,ep⟩ := gain (hy _ hp)
  obtain ⟨ko,po,eo⟩ := gain (hy 0 (by simpa using B.positive.le))
  obtain ⟨kc,pc,ec⟩ := gain hc
  have r := signed_chart_rule (Z:=Z) hj k0 hz
  dsimp only at r
  simp only [en,ep,eo,ec]
  have bc : decide (0<J*ko*B.k)=decide (0<J*B.k) := by
    simp only [show J*ko*B.k=J*B.k*ko by ring,rescale_bit po]
  have cc : decide (0< -Z*(J*kc))=decide (0< -Z*J) := by simp only [←mul_assoc,rescale_bit pc]
  rw [bc,cc]
  have fresh1 : Z*(deriv (pushed L ρ) (-(ρ/2))*B.k*(J*kn)) =
      (Z*(J*B.k)/8)*(8*deriv (pushed L ρ) (-(ρ/2))*kn) := by ring
  have fresh2 : Z*(deriv (pushed L ρ) (ρ/2)*B.k*(J*kp)) =
      (-(Z*(J*B.k)/8))*(8*(-deriv (pushed L ρ) (ρ/2))*kp) := by ring
  have d := pushed_transverse L hr
  simp only [fresh1,fresh2,rescale_bit (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) d.1) pn),
    rescale_bit (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) (neg_pos.mpr d.2)) pp)]
  refine ⟨r.1,r.2.1,r.2.2.trans ?_,rfl⟩
  have he : (0 < B.k) ↔ (E.other+B.k*(-(ρ/2)) < E.other+B.k*(ρ/2)) := by
    rcases B.sign with h|h <;> rw [h] <;> constructor <;> intro _ <;> linarith
  simp only [he]
end
end KnotRemanence.Oriented.EdgeStrip.Selected
