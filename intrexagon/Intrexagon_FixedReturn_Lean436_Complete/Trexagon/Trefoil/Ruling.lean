import TrexagonCompat
import Mathlib.Tactic

namespace Trefoil.Ruling

theorem opposite_coordinates {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U W : E) {p q A P Q : ℝ} (hp : 0 < p) (hpq : p < q)
    (ha : A ≠ 0) (same : 0 < P*Q) :
    ∃ α β : ℝ, α*β < 0 ∧
      A • U = α • (P • (U + p • W)) + β • (Q • (U + q • W)) := by
  have hq : 0 < q := hp.trans hpq
  have hA : 0 < A^2 := sq_pos_of_ne_zero ha
  have hd : 0 < q-p := sub_pos.mpr hpq
  have hP : P ≠ 0 := left_ne_zero_of_mul same.ne'
  have hQ : Q ≠ 0 := right_ne_zero_of_mul same.ne'
  let α := A*q / ((q-p)*P)
  let β := -(A*p) / ((q-p)*Q)
  have hpCoef : α*P = A*q/(q-p) := by dsimp [α]; field_simp <;> ring
  have hqCoef : β*Q = -(A*p)/(q-p) := by dsimp [β]; field_simp <;> ring
  refine ⟨α,β,?_,?_⟩
  · have he : α*β = -(A^2*p*q)/((q-p)^2*(P*Q)) := by
      dsimp [α,β]; field_simp <;> ring
    rw [he]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  · have hsum : A*q/(q-p) + -(A*p)/(q-p) = A := by field_simp <;> ring
    have hcancel : A*q/(q-p)*p + -(A*p)/(q-p)*q = 0 := by field_simp <;> ring
    rw [← mul_smul, ← mul_smul, hpCoef, hqCoef, smul_add, smul_add, ← mul_smul, ← mul_smul]
    calc
      _ = (A*q/(q-p) + -(A*p)/(q-p)) • U +
          (A*q/(q-p)*p + -(A*p)/(q-p)*q) • W := by rw [hsum, hcancel, zero_smul, add_zero]
      _ = _ := by simp only [add_smul]; abel

theorem lateral_coefficients {p x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Ioo 0 1) (hxp : x ≠ p) :
    0 < (x-p) * (p*x*(1-x) / ((p-1)*(p-x))) ∧
    0 < (x-p) * (x*(1-x)*(p-1) / (p*(p-x))) := by
  obtain ⟨hp₀, hp₁⟩ := hp
  obtain ⟨hx₀, hx₁⟩ := hx
  have A : 0 < 1-p := sub_pos.mpr hp₁
  have B : 0 < 1-x := sub_pos.mpr hx₁
  have d : p-x ≠ 0 := sub_ne_zero.mpr hxp.symm
  have e : p-1 ≠ 0 := sub_ne_zero.mpr hp₁.ne
  constructor
  · have eq : (x-p)*(p*x*(1-x)/((p-1)*(p-x))) = p*x*(1-x)/(1-p) := by
      field_simp <;> ring
    rw [eq]; positivity
  · have eq : (x-p)*(x*(1-x)*(p-1)/(p*(p-x))) = x*(1-x)*(1-p)/p := by
      field_simp <;> ring
    rw [eq]; positivity

end Trefoil.Ruling
