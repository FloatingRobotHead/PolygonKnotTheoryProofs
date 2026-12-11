import TrexagonCompat
import Trefoil.PlaneMotion
import StandardTorusTarget
import StandardTorusCrossings

namespace Trefoil.Diagram.StandardMatch
open Real Set
noncomputable section

def alignCentered (p : Plane) : Plane :=
  (135*p.1+185*p.2, 85*√3*(p.2-p.1))

def unalignCentered (v : Plane) : Plane :=
  ((v.1-185*(v.2/(85*√3)))/320,(v.1+135*(v.2/(85*√3)))/320)

theorem align_unalign (v : Plane) : alignCentered (unalignCentered v)=v := by
  have h : √3≠0 := by positivity
  apply Prod.ext <;> dsimp [alignCentered,unalignCentered] <;> field_simp [h] <;> ring

theorem unalign_align (p : Plane) : unalignCentered (alignCentered p)=p := by
  have h : √3≠0 := by positivity
  apply Prod.ext <;> dsimp [alignCentered,unalignCentered] <;> field_simp [h] <;> ring

theorem unalign_continuous : Continuous unalignCentered := by unfold unalignCentered; fun_prop

theorem unalign_smul (k : ℝ) (p : Plane) : unalignCentered (k • p)=k • unalignCentered p := by
  apply Prod.ext <;> dsimp [unalignCentered] <;> ring

theorem unalign_nonzero {v : Plane} (h : v≠0) : unalignCentered v≠0 := by
  intro e; apply h
  rw [←align_unalign v,e]; apply Prod.ext <;> norm_num [alignCentered]

def alignedLength (p : Plane) : ℝ := √((alignCentered p).1^2+(alignCentered p).2^2)

theorem alignCentered_apply (p : Plane) : alignCentered (16*p.1-1,16*p.2-1)=align p := rfl

theorem alignedLength_sq (p : Plane) :
    alignedLength p ^ 2 = (alignCentered p).1^2+(alignCentered p).2^2 := by
  exact sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem alignedLength_pos {p : Plane} (pn : p ≠ 0) : 0 < alignedLength p := by
  apply sqrt_pos.mpr
  by_contra! h
  have x : (alignCentered p).1=0 := by nlinarith [sq_nonneg (alignCentered p).1,sq_nonneg (alignCentered p).2]
  have y : (alignCentered p).2=0 := by nlinarith [sq_nonneg (alignCentered p).1,sq_nonneg (alignCentered p).2]
  change 135*p.1+185*p.2=0 at x
  change 85*√3*(p.2-p.1)=0 at y
  have eq := (mul_eq_zero.mp y).resolve_left (show 85*√3 ≠ 0 by positivity)
  apply pn; apply Prod.ext <;> change _=(0:ℝ) <;> linarith

def unitX (p : Plane) := (alignCentered p).1 / alignedLength p

theorem unitX_bounds {p : Plane} (pn : p≠0) : unitX p ∈ Icc (-1:ℝ) 1 := by
  have pos := alignedLength_pos pn
  have eq := alignedLength_sq p
  unfold unitX
  exact ⟨(le_div_iff₀ pos).mpr (by nlinarith [sq_nonneg (alignCentered p).2]),
    (div_le_iff₀ pos).mpr (by nlinarith [sq_nonneg (alignCentered p).2])⟩

private theorem wedge_difference (p : Plane) :
    4*(alignCentered p).1^2-alignedLength p ^2 = 600*(11*p.1+5*p.2)*(5*p.1+27*p.2) := by
  rw [alignedLength_sq]; dsimp [alignCentered]
  linear_combination -(85*(p.2-p.1))^2 * (sq_sqrt (by norm_num : (0:ℝ)≤3))

theorem in_positive_wedge {p : Plane} (pn : p≠0) :
    1/2 < unitX p ↔ 0<11*p.1+5*p.2 ∧ 0<5*p.1+27*p.2 := by
  have pos := alignedLength_pos pn
  have dif := wedge_difference p
  have mid : (alignCentered p).1 = 10*(11*p.1+5*p.2)+5*(5*p.1+27*p.2) := by dsimp [alignCentered]; ring
  rw [unitX,lt_div_iff₀ pos]
  constructor
  · intro h
    have pp : 0 < (11*p.1+5*p.2)*(5*p.1+27*p.2) := by
      nlinarith only [dif,mul_pos (show 0<2*(alignCentered p).1-alignedLength p by linarith)
        (show 0<2*(alignCentered p).1+alignedLength p by linarith)]
    rcases mul_pos_iff.mp pp with ok|bad
    · exact ok
    · exfalso; linarith [bad.1,bad.2]
  · rintro ⟨l,r⟩
    have plus : 0<2*(alignCentered p).1+alignedLength p := by linarith
    have product : 0 < (2*(alignCentered p).1-alignedLength p)*(2*(alignCentered p).1+alignedLength p) := by
      nlinarith only [dif,mul_pos l r]
    have := pos_of_mul_pos_left product plus.le
    linarith

theorem on_positive_wedge {p : Plane} (pn : p≠0) :
    unitX p = 1/2 ↔
      (11*p.1+5*p.2=0 ∧ 0≤5*p.1+27*p.2) ∨ (5*p.1+27*p.2=0 ∧ 0≤11*p.1+5*p.2) := by
  have pos := alignedLength_pos pn
  have dif := wedge_difference p
  have mid : (alignCentered p).1 = 10*(11*p.1+5*p.2)+5*(5*p.1+27*p.2) := by dsimp [alignCentered]; ring
  rw [unitX,div_eq_iff pos.ne']
  constructor
  · intro h
    have zero : (11*p.1+5*p.2)*(5*p.1+27*p.2)=0 := by rw [h] at dif; nlinarith only [dif]
    rcases mul_eq_zero.mp zero with l|r
    · exact Or.inl ⟨l,by linarith⟩
    · exact Or.inr ⟨r,by linarith⟩
  · rintro (⟨l,r⟩|⟨r,l⟩)
    · rw [l,mul_zero,zero_mul] at dif; nlinarith
    · rw [r,mul_zero] at dif; nlinarith

theorem on_negative_axis {p : Plane} (pn : p≠0) :
    unitX p = -1 ↔ p.1=p.2 ∧ p.1≤0 := by
  have pos := alignedLength_pos pn
  have eq := alignedLength_sq p
  rw [unitX,div_eq_iff pos.ne']
  constructor
  · intro h
    have y0 : (alignCentered p).2=0 := by rw [h] at eq; nlinarith
    change 85*√3*(p.2-p.1)=0 at y0
    have same := (mul_eq_zero.mp y0).resolve_left (show 85*√3≠0 by positivity)
    change 135*p.1+185*p.2= -1*alignedLength p at h
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨same,left⟩
    have y0 : (alignCentered p).2=0 := by dsimp [alignCentered]; rw [same]; ring
    have sx : (alignCentered p).1 ≤ 0 := by dsimp [alignCentered]; linarith
    rw [y0,zero_pow (by decide : 2 ≠ 0),add_zero] at eq
    nlinarith

end
end Trefoil.Diagram.StandardMatch
