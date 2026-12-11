module

public import KnotRemanence.LongCutSphereRotation

@[expose] public section
namespace KnotRemanence
open Set Filter Topology OnePoint
noncomputable section

def cutRadialFactor (C : ℝ) (p : PullSpace) : ℝ :=
  Real.sqrt (cutDenominator C p / cutSpaceSquare p)

theorem cutSpaceSquare_smul (t : ℝ) (p : PullSpace) :
    cutSpaceSquare (t • p) = t^2 * cutSpaceSquare p := by
  change (t*p 0)^2+(t*p 1)^2+(t*p 2)^2 = t^2*(p 0^2+p 1^2+p 2^2)
  ring

theorem cutDenominator_smul (C t : ℝ) (p : PullSpace) :
    cutDenominator C (t • p) = t^2 * cutDenominator C p := by
  have he : cutDenominator C (cutReflect p) = cutDenominator C p := by
    simpa using cutDenominator_smul_reflect C 1 p
  calc
    _ = cutDenominator C (t • cutReflect (cutReflect p)) := by rw [cutReflect_involutive]
    _ = t^2 * cutDenominator C (cutReflect p) := cutDenominator_smul_reflect _ _ _
    _ = _ := by rw [he]

theorem cutRadialFactor_pos (C : ℝ) {p : PullSpace} (hp : p ≠ 0) :
    0 < cutRadialFactor C p :=
  Real.sqrt_pos_of_pos (div_pos (cutDenominator_pos C hp) (cutSpaceSquare_pos hp))

theorem cutRadialFactor_sq (C : ℝ) {p : PullSpace} (hp : p ≠ 0) :
    cutRadialFactor C p ^ 2 = cutDenominator C p / cutSpaceSquare p :=
  Real.sq_sqrt (div_nonneg (cutDenominator_pos C hp).le (cutSpaceSquare_pos hp).le)

theorem cutRadialFactor_scaling (C : ℝ) {t : ℝ} (ht : t ≠ 0) (p : PullSpace) :
    cutRadialFactor C (t • p) = cutRadialFactor C p := by
  unfold cutRadialFactor
  rw [cutDenominator_smul,cutSpaceSquare_smul,mul_div_mul_left _ _ (pow_ne_zero _ ht)]

theorem cutRadialFactor_scaling_reflect (C : ℝ) {t : ℝ} (ht : t ≠ 0) (p : PullSpace) :
    cutRadialFactor C (t • cutReflect p) = cutRadialFactor C p := by
  unfold cutRadialFactor
  rw [cutDenominator_smul_reflect,cutSpaceSquare_smul_reflect,
    mul_div_mul_left _ _ (pow_ne_zero _ ht)]

theorem cutRadialFactor_bounds (C : ℝ) (p : PullSpace) :
    ‖cutRadialFactor C p‖ ≤ 1 ∧ ‖(cutRadialFactor C p)⁻¹‖ ≤ 1+C^2 := by
  by_cases hp : p = 0
  · subst p
    have hz : cutRadialFactor C 0 = 0 := by simp [cutRadialFactor,cutSpaceSquare,cutPlaneSquare]
    rw [hz,inv_zero,norm_zero]
    exact ⟨zero_le_one,by positivity⟩
  have hs := cutSpaceSquare_pos hp
  have hr := cutRadialFactor_pos C hp
  have hk : 1 ≤ 1+C^2 := by linarith [sq_nonneg C]
  have hd : cutDenominator C p ≤ cutSpaceSquare p := by
    apply max_le
    · change cutPlaneSquare p ≤ cutPlaneSquare p+p 2^2
      linarith [sq_nonneg (p 2)]
    · exact (div_le_iff₀ (zero_lt_one.trans_le hk)).mpr (by nlinarith [mul_nonneg hs.le (sq_nonneg C)])
  have hu : cutRadialFactor C p ≤ 1 := by
    rw [cutRadialFactor]
    exact (Real.sqrt_le_iff).mpr ⟨zero_le_one,by simpa using (div_le_one hs).mpr hd⟩
  have h' : (1+C^2)⁻¹ ≤ cutRadialFactor C p ^ 2 := by
    rw [cutRadialFactor_sq C hp]
    have he : cutSpaceSquare p / (1+C^2) ≤ cutDenominator C p := le_max_right _ _
    exact (le_div_iff₀ hs).mpr (by simpa [div_eq_mul_inv,mul_comm] using he)
  have hb : (1+C^2)⁻¹ ≤ cutRadialFactor C p := h'.trans (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hu)])
  rw [Real.norm_of_nonneg hr.le,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  refine ⟨hu,?_⟩
  have hi := (inv_le_inv₀ hr (inv_pos.mpr (zero_lt_one.trans_le hk))).mpr hb
  simpa only [inv_inv] using hi

theorem cutRadialFactor_continuousOn (C : ℝ) :
    ContinuousOn (cutRadialFactor C) ({0}ᶜ : Set PullSpace) := by
  have h (i : Fin 3) : Continuous (fun p : PullSpace => p i^2) := (continuous_apply i).pow _
  have hd : Continuous cutSpaceSquare := ((h 0).add (h 1)).add (h 2)
  exact Real.continuous_sqrt.comp_continuousOn
    ((cutDenominator_continuous C).continuousOn.div hd.continuousOn
      (fun p hp => (cutSpaceSquare_pos (show p ≠ 0 from hp)).ne'))

theorem radialMap_continuous (f : PullSpace → ℝ) (M : ℝ)
    (hf : ContinuousOn f ({0}ᶜ : Set PullSpace)) (hM : ∀ p, ‖f p‖ ≤ M) :
    Continuous (fun p => f p • p) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst p
    change Tendsto (fun q => f q • q) (𝓝 (0:PullSpace)) (𝓝 (f 0 • 0))
    rw [smul_zero]
    apply squeeze_zero_norm (a := fun q => M*‖q‖)
    · intro q
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg q)
    · have h : Tendsto (fun q : PullSpace => ‖q‖) (𝓝 0) (𝓝 ‖(0:PullSpace)‖) :=
        continuous_norm.continuousAt
      simpa using h.const_mul M
  · have hn := isClosed_singleton.isOpen_compl.mem_nhds (show p ∈ ({0}ᶜ : Set PullSpace) from hp)
    exact (hf.continuousAt hn).smul continuousAt_id

def cutRadialHomeomorph (C : ℝ) : PullSpace ≃ₜ PullSpace where
  toFun p := cutRadialFactor C p • p
  invFun p := (cutRadialFactor C p)⁻¹ • p
  left_inv p := by
    change (cutRadialFactor C (cutRadialFactor C p • p))⁻¹ • (cutRadialFactor C p • p) = p
    by_cases h : p = 0
    · simp [h]
    have hp := (cutRadialFactor_pos C h).ne'
    rw [cutRadialFactor_scaling C hp,smul_smul,inv_mul_cancel₀ hp,one_smul]
  right_inv p := by
    change cutRadialFactor C ((cutRadialFactor C p)⁻¹ • p) • ((cutRadialFactor C p)⁻¹ • p) = p
    by_cases h : p = 0
    · simp [h]
    have hp := (cutRadialFactor_pos C h).ne'
    rw [cutRadialFactor_scaling C (inv_ne_zero hp),smul_smul,mul_inv_cancel₀ hp,one_smul]
  continuous_toFun := radialMap_continuous _ 1 (cutRadialFactor_continuousOn C)
    (fun p => (cutRadialFactor_bounds C p).1)
  continuous_invFun := radialMap_continuous _ (1+C^2)
    ((cutRadialFactor_continuousOn C).inv₀ (fun p hp =>
      (cutRadialFactor_pos C (show p ≠ 0 from hp)).ne'))
    (fun p => (cutRadialFactor_bounds C p).2)

theorem cutRadial_conjugates (C : ℝ) {p : PullSpace} (hp : p ≠ 0) :
    cutRadialHomeomorph C (cutInversion C p) =
      (cutSpaceSquare (cutRadialHomeomorph C p))⁻¹ • cutReflect (cutRadialHomeomorph C p) := by
  let r := cutRadialFactor C p
  have hr : r ≠ 0 := (cutRadialFactor_pos C hp).ne'
  have hd := (cutDenominator_pos C hp).ne'
  have hs := (cutSpaceSquare_pos hp).ne'
  have he : r^2*cutSpaceSquare p = cutDenominator C p := by
    rw [cutRadialFactor_sq C hp,div_mul_cancel₀ _ hs]
  change cutRadialFactor C ((cutDenominator C p)⁻¹ • cutReflect p) •
      ((cutDenominator C p)⁻¹ • cutReflect p) =
    (cutSpaceSquare (r • p))⁻¹ • cutReflect (r • p)
  rw [cutRadialFactor_scaling_reflect C (inv_ne_zero hd),cutSpaceSquare_smul,he,cutReflect_smul,
    smul_smul,smul_smul,mul_comm r]

def cutAmbientIsotopy (C : ℝ) : AmbientIsotopy (OnePoint PullSpace) :=
  cutSphereTurnIsotopy.conjugate ((cutRadialHomeomorph C).onePointCongr.trans cutSphereHomeomorph)

theorem cutAmbient_finite (C : ℝ) {p : PullSpace} (hp : p ≠ 0) :
    (cutAmbientIsotopy C).homeomorph 1 (p : OnePoint PullSpace) =
      (cutInversion C p : OnePoint PullSpace) := by
  let A := cutRadialHomeomorph C
  let E := A.onePointCongr.trans cutSphereHomeomorph
  have hAp : A p ≠ 0 := by
    intro h
    apply hp
    apply A.injective
    simpa [A,cutRadialHomeomorph] using h
  apply E.injective
  change E (E.symm (cutSphereTurn (Real.pi*((1:unitInterval):ℝ)) (E (p : OnePoint PullSpace)))) =
    E (cutInversion C p : OnePoint PullSpace)
  rw [E.apply_symm_apply]
  have ht : Real.pi*((1:unitInterval):ℝ) = Real.pi := by simp
  rw [ht]
  change cutSphereTurn Real.pi (cutStereo (A p)) = cutStereo (A (cutInversion C p))
  rw [cutRadial_conjugates C hp,cutStereo_reflected_inversion hAp]

theorem cutAmbient_origin (C : ℝ) :
    (cutAmbientIsotopy C).homeomorph 1 ((0:PullSpace) : OnePoint PullSpace) = ∞ := by
  let E := (cutRadialHomeomorph C).onePointCongr.trans cutSphereHomeomorph
  apply E.injective
  change E (E.symm (cutSphereTurn (Real.pi*((1:unitInterval):ℝ))
    (E ((0:PullSpace) : OnePoint PullSpace)))) = E ∞
  rw [E.apply_symm_apply]
  have he : cutRadialHomeomorph C 0 = 0 := by
    change cutRadialFactor C 0 • (0:PullSpace) = 0
    exact smul_zero _
  have ht : Real.pi*((1:unitInterval):ℝ) = Real.pi := by simp
  change cutSphereTurn (Real.pi*((1:unitInterval):ℝ))
    (cutStereo (cutRadialHomeomorph C 0)) = cutNorth
  rw [ht,he]
  apply Subtype.ext
  funext i
  fin_cases i <;> norm_num [cutSphereTurn,cutStereo,cutSpaceSquare,cutPlaneSquare,cutNorth]

end
end KnotRemanence
