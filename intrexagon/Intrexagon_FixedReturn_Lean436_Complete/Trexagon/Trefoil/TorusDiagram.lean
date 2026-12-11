import TrexagonCompat
import Trefoil.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace Trefoil.Diagram
open Set Real

noncomputable def radius (t : ℝ) := 2+cos (3*t)
noncomputable def torusScreen (t : ℝ) : ℝ × ℝ := (radius t*cos (2*t),radius t*sin (2*t))
noncomputable def torusHeight (t : ℝ) := sin (3*t)

theorem lifted_torus_screen :
    range (fun t => !₂[(torusScreen t).1,(torusScreen t).2,torusHeight t]) = torusTrefoil false := rfl

private theorem radius_pos (t : ℝ) : 0<radius t := by
  dsimp [radius]; linarith [neg_one_le_cos (3*t)]

private theorem radius_sq (t : ℝ) : (torusScreen t).1^2+(torusScreen t).2^2=(radius t)^2 := by
  simp only [torusScreen,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]

private theorem opposite (s : ℝ) : cos (3*(s+π)) = -cos (3*s) := by
  rw [show 3*(s+π)=(3*s+π)+2*π by ring,cos_add_two_pi,cos_add_pi]

private theorem half_turn {s t : ℝ} (hs : 0≤s) (ht : t<2*π) (h : s<t)
    (eq : torusScreen s = torusScreen t) : t=s+π ∧ cos (3*s)=0 := by
  have sq := (radius_sq s).symm.trans ((congrArg (fun a : ℝ × ℝ => a.1^2+a.2^2) eq).trans (radius_sq t))
  have rad : radius s = radius t := by nlinarith [radius_pos s,radius_pos t,sq]
  have cx := congrArg Prod.fst eq
  have sx := congrArg Prod.snd eq
  change radius s*cos (2*s)=radius t*cos (2*t) at cx
  change radius s*sin (2*s)=radius t*sin (2*t) at sx
  rw [←rad] at cx sx
  have C := mul_left_cancel₀ (radius_pos s).ne' cx
  have S := mul_left_cancel₀ (radius_pos s).ne' sx
  have diff : cos (2*t-2*s)=1 := by
    rw [cos_sub,←C,←S]; nlinarith only [sin_sq_add_cos_sq (2*s)]
  obtain ⟨k,ek⟩ := (cos_eq_one_iff _).mp diff
  have kpos : 0 < k := by
    by_contra! bad
    have d := mul_nonpos_of_nonpos_of_nonneg (show (k:ℝ) ≤ 0 by exact_mod_cast bad) (show 0≤2*π by positivity)
    linarith
  have kup : k < 2 := by
    by_contra! bad
    have d := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ k by exact_mod_cast bad) (show 0≤2*π by positivity)
    linarith
  have ek1 : k=1 := by omega
  subst k
  norm_num at ek
  have e : t=s+π := by linarith
  refine ⟨e,?_⟩
  dsimp [radius] at rad
  rw [e,opposite] at rad
  linarith

theorem torus_double_points {s t : ℝ} (hs : 0≤s) (ht : t<2*π) (h : s<t) :
    torusScreen s = torusScreen t ↔ t=s+π ∧ (s=π/6 ∨ s=π/2 ∨ s=5*π/6) := by
  constructor
  · intro eq
    obtain ⟨e,z⟩ := half_turn hs ht h eq
    obtain ⟨k,hk⟩ := cos_eq_zero_iff.mp z
    have kl : 0≤k := by
      by_contra! bad
      have b : k≤ -1 := by omega
      have d := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ -1 by exact_mod_cast b) pi_pos.le
      nlinarith only [hs,hk,d,pi_pos]
    have ku : k≤2 := by
      by_contra! bad
      have b : 3≤k := by omega
      have d := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ k by exact_mod_cast b) pi_pos.le
      nlinarith only [ht,e,hk,d,pi_pos]
    refine ⟨e,?_⟩
    interval_cases k <;> norm_num at hk <;> first | (left; linarith) | (right; left; linarith) | (right; right; linarith)
  · rintro ⟨rfl,times⟩
    have z : cos (3*s)=0 := by
      rcases times with rfl|rfl|rfl
      · rw [show 3*(π/6)=π/2 by ring,cos_pi_div_two]
      · rw [show 3*(π/2)=π/2+π by ring,cos_add_pi,cos_pi_div_two,neg_zero]
      · rw [show 3*(5*π/6)=π/2+2*π by ring,cos_add_two_pi,cos_pi_div_two]
    simp [torusScreen,radius,opposite,z,show 2*(s+π)=2*s+2*π by ring]

theorem torus_crossing_heights : torusHeight (π/6) = 1 ∧ torusHeight (π/2) = -1 ∧
    torusHeight (5*π/6) = 1 ∧ ∀ t, torusHeight (t+π) = -torusHeight t := by
  simp [torusHeight,show 3*(π/6)=π/2 by ring,show 3*(π/2)=π/2+π by ring,
    show 3*(5*π/6)=π/2+2*π by ring,show ∀ t:ℝ, 3*(t+π)=(3*t+π)+2*π by intro; ring]

end Trefoil.Diagram
