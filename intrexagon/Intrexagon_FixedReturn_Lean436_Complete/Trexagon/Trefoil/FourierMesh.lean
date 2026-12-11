import TrexagonCompat
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

namespace Trefoil.FourierMesh
open Set Real
noncomputable section

structure Harmonic where
  freq : ℕ
  cosine : ℚ
  sine : ℚ
deriving Repr

def value (p : List Harmonic) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | m :: ms => m.cosine*Real.cos (m.freq*x) + m.sine*Real.sin (m.freq*x) + value ms x

def differentiate (p : List Harmonic) : List Harmonic :=
  p.map (fun m => ⟨m.freq,m.freq*m.sine,-(m.freq*m.cosine)⟩)

def amplitude (p : List Harmonic) : ℚ :=
  match p with
  | [] => 0
  | m :: ms => |m.cosine| + |m.sine| + amplitude ms

theorem value_bound (p : List Harmonic) (x : ℝ) : |value p x| ≤ (amplitude p : ℝ) := by
  induction p with
  | nil => simp [value,amplitude]
  | cons m ms ih =>
    simp only [value,amplitude,Rat.cast_add,Rat.cast_abs]
    apply (abs_add_le ..).trans
    apply add_le_add _ ih
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

theorem value_deriv (p : List Harmonic) (x : ℝ) :
    HasDerivAt (value p) (value (differentiate p) x) x := by
  induction p with
  | nil => simpa [value,differentiate] using! (hasDerivAt_const x (0:ℝ))
  | cons m ms ih =>
    have arg := (hasDerivAt_id x).const_mul (m.freq:ℝ)
    have h := ((arg.cos.const_mul (m.cosine:ℝ)).add (arg.sin.const_mul (m.sine:ℝ))).add ih
    convert! h using 1
    simp [differentiate,value]; ring

private theorem upper_error {f g k : ℝ → ℝ} {M : ℝ}
    (d : ∀ x, HasDerivAt f (g x) x) (dd : ∀ x, HasDerivAt g (k x) x)
    (lower : ∀ x, -M ≤ k x) (a b u : ℝ) (hu : u∈Icc 0 1) :
    f ((1-u)*a+u*b)-((1-u)*f a+u*f b) ≤ M/2*u*(1-u)*(b-a)^2 := by
  let F := fun x => f x+M/2*x^2
  have first (x) : HasDerivAt F (g x+M*x) x := by
    convert! (d x).add (((hasDerivAt_id x).pow 2).const_mul (M/2)) using 1 <;> simp [F] <;> ring
  have second (x) : HasDerivAt (deriv F) (k x+M) x := by
    rw [show deriv F=(fun x => g x+M*x) from funext (fun x => (first x).deriv)]
    simpa only [Pi.add_apply, id_eq, mul_one] using! (dd x).add ((hasDerivAt_id x).const_mul M)
  have cv := convexOn_of_deriv2_nonneg' (D:=univ) convex_univ
    (fun x _ => (first x).differentiableAt.differentiableWithinAt)
    (fun x _ => (second x).differentiableAt.differentiableWithinAt)
    (fun x _ => show 0≤deriv (deriv F) x by rw [(second x).deriv]; linarith [lower x])
  have h := cv.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  simp only [smul_eq_mul,F] at h
  linarith only [h]

theorem interpolation_error (p : List Harmonic) (a b u : ℝ) (hu : u∈Icc 0 1) :
    |value p ((1-u)*a+u*b)-((1-u)*value p a+u*value p b)| ≤
      (amplitude (differentiate (differentiate p)):ℝ)*(b-a)^2/8 := by
  let M : ℝ := amplitude (differentiate (differentiate p))
  have bd := value_bound (differentiate (differentiate p))
  have pos : 0≤M := (abs_nonneg _).trans (bd 0)
  have r := upper_error (M:=M) (value_deriv p) (value_deriv (differentiate p))
    (fun x => (abs_le.mp (bd x)).1) a b u hu
  have l := upper_error (M:=M) (fun x => (value_deriv p x).neg) (fun x => (value_deriv (differentiate p) x).neg)
    (fun x => neg_le_neg (abs_le.mp (bd x)).2) a b u hu
  simp only [Pi.neg_apply] at l
  have bound : M/2*u*(1-u)*(b-a)^2 ≤ M*(b-a)^2/8 := by
    nlinarith only [mul_nonneg (mul_nonneg pos (sq_nonneg (b-a))) (sq_nonneg (u-1/2))]
  change _ ≤ M*(b-a)^2/8
  exact abs_le.mpr ⟨by linarith only [l,bound],r.trans bound⟩

theorem cell_width (q h : ℝ) (pos : 0≤h) :
    |2*Real.arctan (q+h)-2*Real.arctan q| ≤ 2*h := by
  have bd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜:=ℝ) (C:=1)
    (fun (x : ℝ) (_ : x∈(univ:Set ℝ)) => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun (x : ℝ) (_ : x∈(univ:Set ℝ)) => by
      change ‖1/(1+x^2)‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x])
    convex_univ (mem_univ q) (mem_univ (q+h))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg pos,one_mul] at bd
  rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith

theorem rational_cell_error (p : List Harmonic) (offset q : ℝ) (N : ℕ) (pos : 0<N)
    (u : ℝ) (hu : u∈Icc 0 1) :
    let a := offset+2*Real.arctan q
    let b := offset+2*Real.arctan (q+1/(N:ℝ))
    |value p ((1-u)*a+u*b)-((1-u)*value p a+u*value p b)| ≤
      (amplitude (differentiate (differentiate p)):ℝ)/(2*(N:ℝ)^2) := by
  dsimp only
  have np : (0:ℝ)<N := by exact_mod_cast pos
  have width := cell_width q (1/(N:ℝ)) (by positivity)
  have w2 := pow_le_pow_left₀ (abs_nonneg _) width 2
  rw [sq_abs] at w2
  apply (interpolation_error _ _ _ _ hu).trans
  rw [add_sub_add_left_eq_sub]
  have mp := (abs_nonneg _).trans (value_bound (differentiate (differentiate p)) 0)
  calc _ ≤ (amplitude (differentiate (differentiate p)):ℝ)*(2*(1/(N:ℝ)))^2/8 := by gcongr
       _ = _ := by field_simp <;> ring

end
end Trefoil.FourierMesh
