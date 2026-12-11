import TrexagonCompat
import Trefoil.TorusDiagram

namespace Trefoil.Diagram.StandardMatch
open Set Real
noncomputable section

def align (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := 16*p.1-1
  let y := 16*p.2-1
  (135*x+185*y,85*√3*(y-x))

theorem align_injective : Function.Injective align := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change 85*√3*((16*y-1)-(16*x-1))=85*√3*((16*w-1)-(16*z-1)) at h₂
  have f := mul_left_cancel₀ (show (85:ℝ)*√3 ≠ 0 by positivity) h₂
  dsimp [align] at h₁
  apply Prod.ext <;> dsimp <;> linarith

theorem crosses (p : ℝ × ℝ) :
    (p=(0,1/5) → align p = (272:ℝ) • torusScreen (π/6)) ∧
    (p=(2/5,0) → align p = (544:ℝ) • torusScreen (-(π/6))) ∧
    (p=(0,0) → align p = (160:ℝ) • torusScreen (-(π/2))) := by
  have C : torusScreen (π/6) = (1,√3) := by
    simp [torusScreen,radius,show 3*(π/6)=π/2 by ring,show 2*(π/6)=π/3 by ring,
      cos_pi_div_three,sin_pi_div_three] <;> ring
  have D : torusScreen (-(π/6)) = (1,-√3) := by
    simp [torusScreen,radius,show 3*(-(π/6))= -(π/2) by ring,
      show 2*(-(π/6))= -(π/3) by ring,cos_pi_div_three,sin_pi_div_three] <;> ring
  have O : torusScreen (-(π/2)) = (-2,0) := by
    simp [torusScreen,radius,show 3*(-(π/2))= -(π/2+π) by ring,
      show 2*(-(π/2))= -π by ring,cos_add_pi,cos_add]
  rw [C,D,O]
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> apply Prod.ext <;>
    norm_num [align] <;> ring

theorem torus_visits (t : ℝ) :
    torusScreen (t-π) = torusScreen t ↔ cos (3*t)=0 := by
  have angle : 2*(t-π)=2*t-2*π := by ring
  have phase : 3*(t-π)=(3*t-π)-2*π := by ring
  simp only [torusScreen,radius,angle,phase,cos_sub_two_pi,sin_sub_two_pi,cos_sub_pi]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only at h₁ h₂
    by_contra n
    have vanish (u : ℝ) (eq : (2+ -cos (3*t))*u=(2+cos (3*t))*u) : u=0 :=
      (mul_eq_zero.mp (show cos (3*t)*u=0 by linarith only [eq])).resolve_left n
    have iden := cos_sq_add_sin_sq (2*t)
    rw [vanish _ h₁,vanish _ h₂] at iden
    norm_num at iden
  · intro e; simp [e]

theorem clockwise_heights :
    torusHeight (π/6)=1 ∧ torusHeight (-(π/6))= -1 ∧ torusHeight (-(π/2))=1 ∧
    ∀ t, torusHeight (t-π)= -torusHeight t := by
  refine ⟨torus_crossing_heights.1,?_,?_,?_⟩
  · simp [torusHeight,show 3*(-(π/6))= -(π/2) by ring]
  · simp [torusHeight,show 3*(-(π/2))= -(π/2+π) by ring,sin_add_pi,sin_add]
  · intro t
    have h := torus_crossing_heights.2.2.2 (t-π)
    simp only [sub_add_cancel] at h
    linarith

end
end Trefoil.Diagram.StandardMatch
