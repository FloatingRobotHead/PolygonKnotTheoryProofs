module

public import KnotRemanence.LongCutSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace KnotRemanence
noncomputable section

def cutSphereTurn (t : ℝ) (w : CutSphere) : CutSphere :=
  ⟨![Real.cos t*w.val 0-Real.sin t*w.val 3,w.val 1,w.val 2,
      Real.sin t*w.val 0+Real.cos t*w.val 3],by
    have hg : w.val 0^2+w.val 1^2+w.val 2^2+w.val 3^2 = 1 := w.2
    change (Real.cos t*w.val 0-Real.sin t*w.val 3)^2+w.val 1^2+w.val 2^2+
      (Real.sin t*w.val 0+Real.cos t*w.val 3)^2 = 1
    linear_combination hg + (w.val 0^2+w.val 3^2)*Real.sin_sq_add_cos_sq t⟩

theorem cutSphereTurn_continuous {X : Type*} [TopologicalSpace X]
    (t : X → ℝ) (w : X → CutSphere) (ht : Continuous t) (hw : Continuous w) :
    Continuous (fun x => cutSphereTurn (t x) (w x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h (i : Fin 4) : Continuous (fun x => (w x).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp hw)
  have hc := Real.continuous_cos.comp ht
  have hs := Real.continuous_sin.comp ht
  fin_cases i
  · exact (hc.mul (h 0)).sub (hs.mul (h 3))
  · exact h 1
  · exact h 2
  · exact (hs.mul (h 0)).add (hc.mul (h 3))

theorem cutSphereTurn_inverse (t : ℝ) (w : CutSphere) :
    cutSphereTurn (-t) (cutSphereTurn t w) = w := by
  apply Subtype.ext
  funext i
  fin_cases i
  · change Real.cos (-t)*(Real.cos t*w.val 0-Real.sin t*w.val 3)-
      Real.sin (-t)*(Real.sin t*w.val 0+Real.cos t*w.val 3) = w.val 0
    rw [Real.cos_neg,Real.sin_neg]
    linear_combination w.val 0 * Real.sin_sq_add_cos_sq t
  · rfl
  · rfl
  · change Real.sin (-t)*(Real.cos t*w.val 0-Real.sin t*w.val 3)+
      Real.cos (-t)*(Real.sin t*w.val 0+Real.cos t*w.val 3) = w.val 3
    rw [Real.cos_neg,Real.sin_neg]
    linear_combination w.val 3 * Real.sin_sq_add_cos_sq t

def cutSphereTurnHomeomorph (t : ℝ) : CutSphere ≃ₜ CutSphere where
  toFun := cutSphereTurn t
  invFun := cutSphereTurn (-t)
  left_inv := cutSphereTurn_inverse t
  right_inv w := by simpa only [neg_neg] using cutSphereTurn_inverse (-t) w
  continuous_toFun := cutSphereTurn_continuous _ _ continuous_const continuous_id
  continuous_invFun := cutSphereTurn_continuous _ _ continuous_const continuous_id

def cutSphereTurnIsotopy : AmbientIsotopy CutSphere where
  homeomorph t := cutSphereTurnHomeomorph (Real.pi*(t:ℝ))
  continuous := cutSphereTurn_continuous _ _
    ((continuous_subtype_val.comp continuous_fst).const_mul _) continuous_snd
  continuous_symm := cutSphereTurn_continuous _ _
    ((continuous_subtype_val.comp continuous_fst).const_mul _).neg continuous_snd
  start := by
    apply Homeomorph.ext
    intro v
    apply Subtype.ext
    funext i
    have h₀ : Real.pi * ((0:unitInterval):ℝ) = 0 := by simp
    change (cutSphereTurn _ v).val i = v.val i
    rw [h₀]
    fin_cases i <;> simp [cutSphereTurn]

def AmbientIsotopy.conjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : AmbientIsotopy Y) (e : X ≃ₜ Y) : AmbientIsotopy X where
  homeomorph t := (e.trans (H.homeomorph t)).trans e.symm
  continuous := e.symm.continuous.comp (H.continuous.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  continuous_symm := e.symm.continuous.comp (H.continuous_symm.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  start := by
    rw [H.start]
    apply Homeomorph.ext
    intro x
    exact e.symm_apply_apply x

theorem cutSpaceSquare_smul_reflect (t : ℝ) (p : PullSpace) :
    cutSpaceSquare (t • cutReflect p) = t^2 * cutSpaceSquare p := by
  change (t * -p 0)^2+(t*p 1)^2+(t*p 2)^2 = t^2*(p 0^2+p 1^2+p 2^2)
  ring

/-- Ordinary reflected inversion is a half-turn in stereographic
coordinates. This equality verifies its orientation by an actual isotopy. -/
theorem cutStereo_reflected_inversion {p : PullSpace} (hp : p ≠ 0) :
    cutStereo ((cutSpaceSquare p)⁻¹ • cutReflect p) =
      cutSphereTurn Real.pi (cutStereo p) := by
  have hd := cutSpaceSquare_pos hp
  have he : cutSpaceSquare ((cutSpaceSquare p)⁻¹ • cutReflect p) = (cutSpaceSquare p)⁻¹ := by
    rw [cutSpaceSquare_smul_reflect]
    field_simp
  apply Subtype.ext
  funext i
  have hcoord (x : ℝ) : 2*((cutSpaceSquare p)⁻¹*x)/(1+(cutSpaceSquare p)⁻¹) =
      2*x/(1+cutSpaceSquare p) := by
    field_simp
    ring
  have hlast : ((cutSpaceSquare p)⁻¹-1)/(1+(cutSpaceSquare p)⁻¹) =
      -((cutSpaceSquare p-1)/(1+cutSpaceSquare p)) := by
    field_simp
    ring
  fin_cases i
  · change 2*((cutSpaceSquare p)⁻¹*(-p 0))/(1+cutSpaceSquare ((cutSpaceSquare p)⁻¹ • cutReflect p)) =
      Real.cos Real.pi*(2*p 0/(1+cutSpaceSquare p))-
      Real.sin Real.pi*((cutSpaceSquare p-1)/(1+cutSpaceSquare p))
    rw [he,hcoord,Real.cos_pi,Real.sin_pi]
    ring
  · change 2*((cutSpaceSquare p)⁻¹*p 1)/(1+cutSpaceSquare ((cutSpaceSquare p)⁻¹ • cutReflect p)) = _
    rw [he,hcoord]
    rfl
  · change 2*((cutSpaceSquare p)⁻¹*p 2)/(1+cutSpaceSquare ((cutSpaceSquare p)⁻¹ • cutReflect p)) = _
    rw [he,hcoord]
    rfl
  · change (cutSpaceSquare ((cutSpaceSquare p)⁻¹ • cutReflect p)-1)/
      (1+cutSpaceSquare ((cutSpaceSquare p)⁻¹ • cutReflect p)) =
      Real.sin Real.pi*(2*p 0/(1+cutSpaceSquare p))+
      Real.cos Real.pi*((cutSpaceSquare p-1)/(1+cutSpaceSquare p))
    rw [he,hlast,Real.cos_pi,Real.sin_pi]
    ring

end
end KnotRemanence
