import IntrexagonConeAlgebra436
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The two positive incidences in the original-arc cone argument

All statements are valid in an arbitrary real vector space. They concern
strict convex incidence; spatial transversality is a separate geometric fact.
-/

namespace Intrexagon.NewConeAlgebra
open Set Filter
open scoped Topology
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

/-- A non-tangent contact with the closed corner can be moved along the same
secant into its open interior. The sole endpoint restriction is needed when
the contact lies on the near side of the triangle. -/
theorem strict_incidence_of_closed_corner
    {A E P B R : V} {w t α β γ : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (atP : P = (1-w) • A + w • B)
    (ap : 0 ≤ α) (bp : 0 ≤ β) (gp : 0 < γ)
    (ab : 0 < α + β) (total : α + β + γ = 1)
    (interiorTime : β = 0 → t < 1)
    (hit : (1-t) • A + t • E = α • P + β • B + γ • R) :
    StrictIncidence A E P B R := by
  have wp : 0 < 1-w := sub_pos.mpr hw.2
  have arepr : A = (1/(1-w)) • P - (w/(1-w)) • B := by
    have rel : (1-w) • A = P - w • B := by rw [atP]; module
    calc
      A = (1-w)⁻¹ • ((1-w) • A) := by rw [smul_smul,inv_mul_cancel₀ wp.ne',one_smul]
      _ = _ := by rw [rel]; simp only [smul_sub,smul_smul,div_eq_mul_inv]; module
  let ca (q : ℝ) := (1-q)/(1-w) + q*α
  let cb (q : ℝ) := -w*(1-q)/(1-w) + q*β
  let cg (q : ℝ) := q*γ
  have continuousA : Continuous ca := by dsimp [ca]; fun_prop
  have continuousB : Continuous cb := by dsimp [cb]; fun_prop
  have totalAt (q : ℝ) : ca q + cb q + cg q = 1 := by
    dsimp [ca,cb,cg]
    field_simp
    nlinarith [congrArg (fun x : ℝ => q*(1-w)*x) total]
  have hitAt (q : ℝ) : (1-q*t) • A + (q*t) • E =
      ca q • P + cb q • B + cg q • R := by
    calc
      _ = (1-q) • A + q • ((1-t) • A + t • E) := by module
      _ = (1-q) • A + q • (α • P + β • B + γ • R) := by rw [hit]
      _ = _ := by rw [arepr]; dsimp [ca,cb,cg]; simp only [div_eq_mul_inv]; module
  rcases lt_or_eq_of_le bp with bpos | bz
  · have nb : ∀ᶠ q in 𝓝 (1 : ℝ), 0 < cb q := by
      apply continuousB.continuousAt.eventually
      apply isOpen_Ioi.mem_nhds
      simpa [cb] using bpos
    obtain ⟨q,qb,ql,qp⟩ := ((nb.filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ q in 𝓝[<] (1 : ℝ), q < 1 from self_mem_nhdsWithin).and
      ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
    have qa : 0 < ca q := add_pos_of_pos_of_nonneg
      (div_pos (sub_pos.mpr ql) wp) (mul_nonneg qp.le ap)
    have qt : q*t < 1 := (mul_le_mul_of_nonneg_left ht.2 qp.le).trans_lt (by simpa using ql)
    exact ⟨q*t,⟨mul_pos qp ht.1,qt⟩,ca q,cb q,cg q,qa,qb,
      mul_pos qp gp,totalAt q,hitAt q⟩
  · have bz : β = 0 := bz.symm
    have apos : 0 < α := by linarith
    have na : ∀ᶠ q in 𝓝 (1 : ℝ), 0 < ca q := by
      apply continuousA.continuousAt.eventually
      apply isOpen_Ioi.mem_nhds
      simpa [ca] using apos
    have nt : ∀ᶠ q in 𝓝 (1 : ℝ), q*t < 1 := by
      have lim : Tendsto (fun q : ℝ => q*t) (𝓝 (1 : ℝ)) (𝓝 t) := by
        simpa using (show Continuous (fun q : ℝ => q*t) by fun_prop).tendsto (1 : ℝ)
      exact lim.eventually_lt_const (interiorTime bz)
    obtain ⟨q,⟨qa,qt⟩,ql⟩ := (((na.and nt).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ q in 𝓝[>] (1 : ℝ), 1 < q from self_mem_nhdsWithin)).exists
    have qp : 0 < q := zero_lt_one.trans ql
    have qb : 0 < cb q := by
      dsimp [cb]; rw [bz,mul_zero,add_zero]
      exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hw.1) (sub_neg.mpr ql)) wp
    exact ⟨q*t,⟨mul_pos qp ht.1,qt⟩,ca q,cb q,cg q,qa,qb,
      mul_pos qp gp,totalAt q,hitAt q⟩

end Intrexagon.NewConeAlgebra
