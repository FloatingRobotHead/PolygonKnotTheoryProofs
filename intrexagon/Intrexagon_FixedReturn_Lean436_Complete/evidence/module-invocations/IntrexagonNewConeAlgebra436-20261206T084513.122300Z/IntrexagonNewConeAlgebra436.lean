import IntrexagonConeAlgebra436
import Mathlib.Tactic.FieldSimp

/-!
# The two positive incidences in the original-arc cone argument

All statements are valid in an arbitrary real vector space. They concern
strict convex incidence; spatial transversality is a separate geometric fact.
-/

namespace Intrexagon.NewConeAlgebra
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The open segment `AB` meets the triangle with three positive barycentric
coordinates. This algebraic predicate does not assume a nondegenerate triangle. -/
def StrictIncidence (A B X Y Z : V) : Prop :=
  ∃ t ∈ Ioo (0 : ℝ) 1, ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    (1-t) • A + t • B = α • X + β • Y + γ • Z

/-- Equal positive total weights normalize to a strict segment-triangle incidence. -/
theorem normalize_positive_weights {A B X Y Z : V} {p q x y z : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (total : p + q = x + y + z)
    (hit : p • A + q • B = x • X + y • Y + z • Z) :
    StrictIncidence A B X Y Z := by
  have dpos : 0 < p + q := add_pos hp hq
  have left : 1 - q/(p+q) = p/(p+q) := by field_simp; ring
  refine ⟨q/(p+q), ⟨div_pos hq dpos, (div_lt_one dpos).mpr (by linarith)⟩,
    x/(p+q), y/(p+q), z/(p+q), div_pos hx dpos, div_pos hy dpos,
    div_pos hz dpos, ?_, ?_⟩
  · rw [←add_div, ←add_div, ←total, div_self dpos.ne']
  · calc
      _ = (p+q)⁻¹ • (p • A + q • B) := by rw [left]; simp only [div_eq_mul_inv]; module
      _ = _ := by rw [hit]; simp only [div_eq_mul_inv]; module

/-- The midpoint collision yields both strict incidences with one uniform
scalar bound. Its variables match the human proof: `L = u A + v D - w R`. -/
theorem two_strict_incidences {A E L R F D : V} {u v w s ε δ : ℝ}
    (up : 0 < u) (vp : 0 < v) (wp : 0 < w)
    (affine : u + v = 1 + w)
    (cross : L = u • A + v • D - w • R)
    (dp : 0 < δ) (slow : δ ≤ s) (shigh : s ≤ 1 - δ)
    (ep : 0 < ε) (eone : ε < 1) (small : ε*u < 2*w*δ)
    (hit : (1-s) • A + s • E =
      (ε/2) • D + (ε/2) • R + (1-ε) • F) :
    StrictIncidence A E L R F ∧ StrictIncidence F D A E L := by
  have sp : 0 < s := dp.trans_le slow
  have su : s < 1 := by linarith
  have gap : 0 < w*(1-s)-ε*u/2 := by
    have bd := mul_le_mul_of_nonneg_left shigh wp.le
    nlinarith
  have rewrite_cross : L = u • A - w • R + v • D := by rw [cross]; module
  have weights := ConeAlgebra.positive_weights up wp vp sp su ep eone gap
  obtain ⟨pa, pe, pl, pr, pf, qa, qe, qf, qd⟩ := weights
  have sums := ConeAlgebra.equal_weight_sums (z := s) (ε := ε)
    (show u-w+v=1 by linarith [affine])
  constructor
  · exact normalize_positive_weights pa pe pl pr pf sums.1
      (ConeAlgebra.first_incidence rewrite_cross hit)
  · exact normalize_positive_weights qf qd qa qe pl sums.2.symm
      (ConeAlgebra.second_incidence rewrite_cross hit).symm

end Intrexagon.NewConeAlgebra
