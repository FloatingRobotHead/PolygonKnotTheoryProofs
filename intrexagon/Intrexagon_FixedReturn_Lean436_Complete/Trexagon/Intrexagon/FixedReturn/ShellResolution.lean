import Intrexagon.FixedReturn.RadialMotion
import Intrexagon.FixedReturn.PhysicalResolution

/-!
# Radial exchange of explicit bumps in a flat separator cap

The separator height is used as the radial parameter. A displacement in its
kernel keeps this coordinate unchanged. The flat-cap identity then constructs
the unit-direction profiles required by the radial isotopy theorem.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric EndpointBall
open scoped Topology
noncomputable section

/-- The central straight strand, parameterized by separator height, with a
transverse bump that preserves that height. -/
def flatCapCurve (P V N : Space) (b : ℝ → ℝ) (r : ℝ) : Space :=
  P + (r - 1) • V + b r • N

theorem flatCapCurve_height (height : Space →L[ℝ] ℝ) {F P V N : Space}
    (atCrossing : height (P-F) = 1) (slope : height V = 1)
    (horizontal : height N = 0) (b : ℝ → ℝ) (r : ℝ) :
    height (flatCapCurve P V N b r - F) = r := by
  have equation : flatCapCurve P V N b r - F = (P-F) + (r-1) • V + b r • N := by
    unfold flatCapCurve
    abel
  rw [equation]
  simp only [map_add, map_smul, smul_eq_mul, atCrossing, slope, horizontal, mul_one, mul_zero]
  ring

/-- The explicit bumped strand becomes a continuous radial graph under the
separator chart. Its unit directions are constructed by division by radius. -/
theorem flat_cap_radial_profile (J : Space ≃ₜ Space) (height : Space →L[ℝ] ℝ)
    {F P V N : Space} {U : Set Space} {r₀ r₁ : ℝ}
    (positive : 0 < r₀) (_order : r₀ ≤ r₁)
    (atCrossing : height (P-F) = 1) (slope : height V = 1)
    (horizontal : height N = 0)
    (flat : ∀ Y ∈ U, ‖J Y‖ = height (Y-F))
    (b : ℝ → ℝ) (cb : ContinuousOn b (Icc r₀ r₁))
    (confined : ∀ r ∈ Icc r₀ r₁, flatCapCurve P V N b r ∈ U) :
    ∃ f : Icc r₀ r₁ → UnitDir, Continuous f ∧
      ∀ r : Icc r₀ r₁, J (flatCapCurve P V N b r) = (r : ℝ) • (f r : Space) := by
  have pos (r : Icc r₀ r₁) : 0 < (r : ℝ) := positive.trans_le r.property.1
  have radial (r : Icc r₀ r₁) : ‖J (flatCapCurve P V N b r)‖ = (r : ℝ) := by
    rw [flat _ (confined r r.property), flatCapCurve_height height atCrossing slope horizontal]
  let f (r : Icc r₀ r₁) : UnitDir := ⟨(r : ℝ)⁻¹ • J (flatCapCurve P V N b r), by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (pos r), radial, inv_mul_cancel₀ (pos r).ne']⟩
  have curveContinuous : Continuous (fun r : Icc r₀ r₁ => flatCapCurve P V N b r) := by
    unfold flatCapCurve
    exact (continuous_const.add ((continuous_subtype_val.sub continuous_const).smul continuous_const)).add
      (cb.domRestrict.smul continuous_const)
  have cf : Continuous f := ((continuous_subtype_val.inv₀ (fun r => (pos r).ne')).smul
    (J.continuous.comp curveContinuous)).subtype_mk _
  refine ⟨f, cf, ?_⟩
  intro r
  exact (smul_inv_smul₀ (pos r).ne' (J (flatCapCurve P V N b r))).symm

/-- Transversality and the nonzero central bump exclude the entire return
ray, not only its crossing point. -/
theorem flatCapCurve_ne_return (normal : Space →L[ℝ] ℝ) {F P V N : Space}
    (returnPlane : normal (P-F) = 0) (chordPlane : normal V = 0)
    (transverse : normal N ≠ 0) (different : V ≠ P-F)
    {b : ℝ → ℝ} (central : b 1 ≠ 0) (r : ℝ) :
    flatCapCurve P V N b r ≠ F + r • (P-F) := by
  intro hit
  have equation : (r-1) • V + b r • N = (r-1) • (P-F) := by
    calc
      _ = flatCapCurve P V N b r - P := by unfold flatCapCurve; abel
      _ = F + r • (P-F) - P := by rw [hit]
      _ = _ := by module
  have scalar := congrArg normal equation
  simp only [map_add, map_smul, smul_eq_mul, returnPlane, chordPlane, mul_zero, zero_add] at scalar
  have zero : b r = 0 := (mul_eq_zero.mp scalar).resolve_right transverse
  have product : (r-1) • (V-(P-F)) = 0 := by
    rw [zero, zero_smul, add_zero] at equation
    rw [smul_sub, equation, sub_self]
  have atOne : r = 1 := by
    have h : r-1 = 0 := (smul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr different)
    linarith
  exact central (atOne ▸ zero)

/-- Two explicit transverse bumps in a flat separator cap are exchanged by
an actual ambient isotopy. The two shell boundary surfaces, the entire shell
exterior, and the full return ray stay fixed throughout. -/
theorem flat_shell_bumps_ambient
    (J : Space ≃ₜ Space) (height normal : Space →L[ℝ] ℝ)
    {F P V N : Space} {U : Set Space} {r₀ r₁ : ℝ}
    (positive : 0 < r₀) (order : r₀ ≤ r₁)
    (center : J F = 0) (unitCrossing : ‖J P‖ = 1)
    (alongReturn : ∀ r : ℝ, 0 < r → J (F + r • (P-F)) = r • J P)
    (atCrossing : height (P-F) = 1) (slope : height V = 1)
    (horizontal : height N = 0)
    (flat : ∀ Y ∈ U, ‖J Y‖ = height (Y-F))
    (returnPlane : normal (P-F) = 0) (chordPlane : normal V = 0)
    (transverse : normal N ≠ 0) (different : V ≠ P-F)
    (b₁ b₂ : ℝ → ℝ) (cb₁ : ContinuousOn b₁ (Icc r₀ r₁))
    (cb₂ : ContinuousOn b₂ (Icc r₀ r₁)) (central₁ : b₁ 1 ≠ 0) (central₂ : b₂ 1 ≠ 0)
    (confined₁ : ∀ r ∈ Icc r₀ r₁, flatCapCurve P V N b₁ r ∈ U)
    (confined₂ : ∀ r ∈ Icc r₀ r₁, flatCapCurve P V N b₂ r ∈ U)
    (ends : b₁ r₀ = b₂ r₀ ∧ b₁ r₁ = b₂ r₁) :
    AmbientIsotopicFixing
      ({Y : Space | ‖J Y‖ ≤ r₀ ∨ r₁ ≤ ‖J Y‖} ∪
        (fun r : ℝ => F + r • (P-F)) '' Ici 0)
      (flatCapCurve P V N b₁ '' Icc r₀ r₁)
      (flatCapCurve P V N b₂ '' Icc r₀ r₁) := by
  obtain ⟨f, cf, rep₁⟩ := flat_cap_radial_profile J height positive order atCrossing slope horizontal
    flat b₁ cb₁ confined₁
  obtain ⟨g, cg, rep₂⟩ := flat_cap_radial_profile J height positive order atCrossing slope horizontal
    flat b₂ cb₂ confined₂
  let q : UnitDir := ⟨J P, by simpa only [mem_sphere, dist_zero_right] using unitCrossing⟩
  have avoids₁ (r : Icc r₀ r₁) : (f r : Space) ≠ (q : Space) := by
    intro hit
    apply flatCapCurve_ne_return normal returnPlane chordPlane transverse different central₁ r
    apply J.injective
    rw [rep₁, alongReturn r (positive.trans_le r.property.1), hit]
  have avoids₂ (r : Icc r₀ r₁) : (g r : Space) ≠ (q : Space) := by
    intro hit
    apply flatCapCurve_ne_return normal returnPlane chordPlane transverse different central₂ r
    apply J.injective
    rw [rep₂, alongReturn r (positive.trans_le r.property.1), hit]
  have boundary (r : Icc r₀ r₁) (hr : (r : ℝ) = r₀ ∨ (r : ℝ) = r₁) : f r = g r := by
    have same : b₁ r = b₂ r := by
      rcases hr with low | high
      · rw [low]; exact ends.1
      · rw [high]; exact ends.2
    apply Subtype.ext
    have eq : (r : ℝ) • (f r : Space) = (r : ℝ) • (g r : Space) := by
      rw [← rep₁, ← rep₂]
      simp only [flatCapCurve, same]
    have cancelled := congrArg (fun Y : Space => (r : ℝ)⁻¹ • Y) eq
    simpa only [inv_smul_smul₀ (positive.trans_le r.property.1).ne'] using cancelled
  obtain ⟨H, forward, inverse, start, at0, _, pole, finish, outside⟩ :=
    radial_graph_isotopy_closed_shell q positive order f g cf cg avoids₁ avoids₂ boundary
  let K (t : Time) := (J.trans (H t)).trans J.symm
  have cfK : Continuous (fun z : Time × Space => K z.1 z.2) :=
    J.symm.continuous.comp (forward.comp (continuous_fst.prodMk (J.continuous.comp continuous_snd)))
  have ciK : Continuous (fun z : Time × Space => (K z.1).symm z.2) :=
    J.symm.continuous.comp (inverse.comp (continuous_fst.prodMk (J.continuous.comp continuous_snd)))
  have acts (r : Icc r₀ r₁) : K 1 (flatCapCurve P V N b₁ r) = flatCapCurve P V N b₂ r := by
    change J.symm (H 1 (J (flatCapCurve P V N b₁ r))) = _
    rw [rep₁, finish, ← rep₂, J.symm_apply_apply]
  refine ⟨K, cfK, ciK, ?_, ?_, ?_⟩
  · intro Y
    change J.symm (H 0 (J Y)) = Y
    rw [start, J.symm_apply_apply]
  · intro t Y hY
    change J.symm (H t (J Y)) = Y
    rcases hY with exterior | ray
    · rw [outside t (J Y) exterior, J.symm_apply_apply]
    · obtain ⟨r, hr, rfl⟩ := ray
      change 0 ≤ r at hr
      rcases hr.eq_or_lt with zero | pos
      · subst r
        simp only [zero_smul, add_zero, center, at0, J.symm_apply_eq]
      · rw [alongReturn r pos, pole t ⟨r,pos⟩]
        exact (congrArg J.symm (alongReturn r pos)).symm.trans (J.symm_apply_apply _)
  · rw [image_image]
    apply image_congr
    intro r hr
    exact acts ⟨r,hr⟩

/-- Rescale the actual chord direction to unit separator-height speed. -/
def capChordDirection (height : Space →L[ℝ] ℝ) (C D : Space) : Space :=
  (height (D-C))⁻¹ • (D-C)

theorem capChordDirection_height (height : Space →L[ℝ] ℝ) {C D : Space}
    (nonzero : height (D-C) ≠ 0) : height (capChordDirection height C D) = 1 := by
  simp only [capChordDirection, map_smul, smul_eq_mul, inv_mul_cancel₀ nonzero]

theorem capChordDirection_normal (height normal : Space →L[ℝ] ℝ) {C D : Space}
    (inPlane : normal (D-C) = 0) : normal (capChordDirection height C D) = 0 := by
  simp only [capChordDirection, map_smul, smul_eq_mul, inPlane, mul_zero]

/-- Independence of the actual two crossing lines supplies the nonparallel
condition used by the shell exchange. -/
theorem capChordDirection_ne_return (height : Space →L[ℝ] ℝ) {F P C D : Space}
    (independent : LinearIndependent ℝ ![D-C, P-F]) :
    capChordDirection height C D ≠ P-F := by
  intro equal
  have sum : (height (D-C))⁻¹ • (D-C) + (-1 : ℝ) • (P-F) = 0 := by
    change capChordDirection height C D + (-1 : ℝ) • (P-F) = 0
    rw [equal]
    module
  have coeff := Fintype.linearIndependent_iff.mp independent ![(height (D-C))⁻¹,-1]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using sum)
  have impossible := coeff 1
  norm_num at impossible

/-- The radial-height formula is the literal original chord parameterization
plus the same transverse displacement. This supplies the geometric trace
identity connecting a central physical bump to the shell curve. -/
theorem flatCapCurve_chord_formula (height : Space →L[ℝ] ℝ)
    {P C D N : Space} {lam₀ : ℝ} (crossing : P = edge C D lam₀)
    (b : ℝ → ℝ) (r : ℝ) :
    flatCapCurve P (capChordDirection height C D) N b r =
      edge C D (lam₀ + (r-1) / height (D-C)) + b r • N := by
  rw [crossing]
  unfold flatCapCurve capChordDirection edge
  rw [div_eq_mul_inv]
  module

end
end Trefoil.FixedReturn
