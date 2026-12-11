import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.Basic

/-! The two finite incidence identities in the one-contraction cone argument. -/

namespace Intrexagon.ConeAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The first strict segment--triangle incidence, before normalizing weights. -/
theorem first_incidence {A E L R F B : V} {l q g z ε : ℝ}
    (cross : L = l • A - q • R + g • B)
    (hit : (1-z) • A + z • E =
      (ε/2) • B + (ε/2) • R + (1-ε) • F) :
    (g*(1-z)+ε*l/2) • A + (g*z) • E =
      (ε/2) • L + (ε*(g+q)/2) • R + (g*(1-ε)) • F := by
  calc
    _ = g • ((1-z) • A + z • E) + (ε*l/2) • A := by module
    _ = g • ((ε/2) • B + (ε/2) • R + (1-ε) • F) + (ε*l/2) • A := by rw [hit]
    _ = _ := by rw [cross]; module

/-- The second strict segment--triangle incidence, before normalizing weights. -/
theorem second_incidence {A E L R F B : V} {l q g z ε : ℝ}
    (cross : L = l • A - q • R + g • B)
    (hit : (1-z) • A + z • E =
      (ε/2) • B + (ε/2) • R + (1-ε) • F) :
    (q*(1-z)-ε*l/2) • A + (q*z) • E + (ε/2) • L =
      (q*(1-ε)) • F + (ε*(q+g)/2) • B := by
  calc
    _ = q • ((1-z) • A + z • E) - (ε*l/2) • A + (ε/2) • L := by module
    _ = q • ((ε/2) • B + (ε/2) • R + (1-ε) • F) -
        (ε*l/2) • A + (ε/2) • L := by rw [hit]
    _ = _ := by rw [cross]; module

/-- Both incidence identities have equal total weight on their two sides. -/
theorem equal_weight_sums {l q g z ε : ℝ} (affine : l-q+g = 1) :
    (g*(1-z)+ε*l/2) + g*z = ε/2 + ε*(g+q)/2 + g*(1-ε) ∧
    (q*(1-z)-ε*l/2) + q*z + ε/2 = q*(1-ε) + ε*(q+g)/2 := by
  constructor <;> nlinarith [congrArg (fun x : ℝ => ε*x) affine]

/-- The compact-distance budget makes the only non-obvious weight positive. -/
theorem positive_gap_of_distance_budget {d D l q z ε : ℝ}
    (_dp : 0 < d) (Dp : 0 < D) (lp : 0 < l) (qp : 0 < q)
    (ep : 0 < ε) (separation : d/2 ≤ (1-z)*D)
    (small : ε < d*q/(2*D*l)) :
    0 < q*(1-z)-ε*l/2 := by
  have scaled : ε*(2*D*l) < d*q := (lt_div_iff₀ (by positivity)).mp small
  have sep := mul_le_mul_of_nonneg_right separation qp.le
  have h : 0 < D*(q*(1-z)-ε*l/2) := by
    nlinarith [mul_pos ep lp, mul_pos Dp (mul_pos ep lp)]
  exact pos_of_mul_pos_right h Dp.le

/-- Every displayed weight in both identities is strictly positive. -/
theorem positive_weights {l q g z ε : ℝ}
    (lp : 0 < l) (qp : 0 < q) (gp : 0 < g)
    (zp : 0 < z) (zu : z < 1) (ep : 0 < ε) (eu : ε < 1)
    (gap : 0 < q*(1-z)-ε*l/2) :
    0 < g*(1-z)+ε*l/2 ∧ 0 < g*z ∧ 0 < ε/2 ∧
    0 < ε*(g+q)/2 ∧ 0 < g*(1-ε) ∧
    0 < q*(1-z)-ε*l/2 ∧ 0 < q*z ∧
    0 < q*(1-ε) ∧ 0 < ε*(q+g)/2 := by
  have z1 : 0 < 1-z := sub_pos.mpr zu
  have e1 : 0 < 1-ε := sub_pos.mpr eu
  exact ⟨by positivity, by positivity, by positivity, by positivity,
    by positivity, gap, by positivity, by positivity, by positivity⟩

end Intrexagon.ConeAlgebra
