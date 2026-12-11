import TrexagonCompat
import Trefoil.TangleWinding

namespace Trefoil.Tangle
open Set

noncomputable def halfTurn («over» : Bool) : C(Time,ℂ) :=
  ⟨fun z => (2:ℂ)⁻¹ * Complex.exp
    ((if «over» then (1:ℂ) else -1) * (Real.pi*(z:ℝ):ℝ) * Complex.I),by
    cases «over» <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop⟩

private theorem size (s z) : ‖halfTurn s z‖ = (1:ℝ)/2 := by
  cases s <;> simp [halfTurn,norm_mul,Complex.norm_exp]

private theorem endpoints (s) : halfTurn s 0 = (2:ℂ)⁻¹ ∧ halfTurn s 1 = -(2:ℂ)⁻¹ := by
  cases s <;> norm_num [halfTurn,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]

theorem identify_ordinary_crossing (p q : C(Time,ℂ)) (s : Bool)
    (inside : ∀ z, ‖p z‖ < 1 ∧ ‖q z‖ < 1)
    (start : p 0 = 0 ∧ q 0 = (2:ℂ)⁻¹) (finish : p 1 = 0 ∧ q 1 = -(2:ℂ)⁻¹)
    (left : ∀ z : Time, (z:ℝ) < 1/2 → 0 < (q z-p z).re)
    (right : ∀ z : Time, 1/2 < (z:ℝ) → (q z-p z).re < 0)
    (atCross : ∀ z : Time, (z:ℝ) = 1/2 →
      if s then 0 < (q z-p z).im else (q z-p z).im < 0) :
    Relative p q 0 (halfTurn s) {0,1} := by
  apply same_crossing_chart
  · intro z
    norm_num [max_lt_iff,(inside z).1,(inside z).2,size]
  · intro z hz
    rcases hz with h|h
    · subst z; exact ⟨start.1,start.2.trans (endpoints s).1.symm⟩
    · obtain rfl : z = 1 := h; exact ⟨finish.1,finish.2.trans (endpoints s).2.symm⟩
  · intro z
    simp only [ContinuousMap.zero_apply,sub_zero]
    have re : (halfTurn s z).re = (2:ℝ)⁻¹ * Real.cos (Real.pi*(z:ℝ)) := by
      cases s <;> simp [halfTurn,Complex.mul_re,Complex.exp_re,Complex.mul_im]
    rcases lt_trichotomy (z:ℝ) (1/2) with h|h|h
    · refine Or.inl ⟨left _ h,?_⟩
      rw [re]
      refine mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨?_,?_⟩)
      · linarith [mul_nonneg Real.pi_pos.le z.property.1,Real.pi_pos]
      · linarith [mul_lt_mul_of_pos_left h Real.pi_pos]
    · right; right
      have m : Real.pi*(z:ℝ) = Real.pi/2 := by rw [h]; ring
      have imag : (halfTurn s z).im = if s then (2:ℝ)⁻¹ else -(2:ℝ)⁻¹ := by
        cases s <;> simp [halfTurn,Complex.mul_im,Complex.exp_im,Complex.mul_re,m]
      cases s
      · exact Or.inr ⟨atCross _ h,by rw [imag]; norm_num⟩
      · exact Or.inl ⟨atCross _ h,by rw [imag]; norm_num⟩
    · refine Or.inr (Or.inl ⟨right _ h,?_⟩)
      rw [re]
      refine mul_neg_of_pos_of_neg (by norm_num) (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_)
      · linarith [mul_lt_mul_of_pos_left h Real.pi_pos]
      · linarith [mul_le_mul_of_nonneg_left z.property.2 Real.pi_pos.le,Real.pi_pos]

theorem resolutions_differ_by_one :
    ∃ L : C(Time,ℂ), L 0 = 0 ∧ L 1 = 2 * Real.pi * Complex.I ∧
      (∀ z, Complex.exp (L z) * halfTurn false z = halfTurn true z) ∧
      ¬ Relative 0 (halfTurn false) 0 (halfTurn true) {0,1} := by
  let L : C(Time,ℂ) := ⟨fun z => 2*(Real.pi*(z:ℝ):ℝ)*Complex.I,by fun_prop⟩
  have zero : L 0 = 0 := by simp [L]
  have one : L 1 = 2 * Real.pi * Complex.I := by simp [L]
  have moves z : Complex.exp (L z)*halfTurn false z = halfTurn true z := by
    simp only [L,ContinuousMap.coe_mk,halfTurn,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
    rw [mul_left_comm,←Complex.exp_add]
    congr 2
    ring
  refine ⟨L,zero,one,moves,?_⟩
  intro iso
  obtain ⟨M,hM,rim⟩ := (relative_iff_log 0 (halfTurn false) 0 (halfTurn true) _
    (by intro z; norm_num [max_lt_iff,size])
    (by intro z h; have := size false z; rw [h] at this; norm_num at this)
    (by intro z hz; rcases hz with h|h
        · subst z; exact ⟨rfl,(endpoints false).1.trans (endpoints true).1.symm⟩
        · obtain rfl : z = 1 := h; exact ⟨rfl,(endpoints false).2.trans (endpoints true).2.symm⟩)).mp iso
  have eq : M = L := based_log_unique M L ((rim _ (by simp)).trans zero.symm) (fun z => by
    have nz : halfTurn false z ≠ 0 := norm_pos_iff.mp (by rw [size]; norm_num)
    apply mul_right_cancel₀ nz
    simpa [moves] using! hM z)
  have h := rim 1 (by simp)
  rw [eq,one] at h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) h

end Trefoil.Tangle
