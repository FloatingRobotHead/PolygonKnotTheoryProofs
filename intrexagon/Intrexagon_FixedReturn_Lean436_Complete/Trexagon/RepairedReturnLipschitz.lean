import TrexagonCompat
import RegularSourceGraphs

namespace Trefoil.Cone
open Set Metric
open scoped Topology NNReal
noncomputable section

def returnTent (ζ z : ℝ) : ℝ := max 0 (min (z-ζ) (1-ζ-z))

theorem returnTent_lipschitz (ζ : ℝ) : LipschitzWith 1 (returnTent ζ) := by
  have left : LipschitzWith 1 (fun z : ℝ => z-ζ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq]
  have right : LipschitzWith 1 (fun z : ℝ => 1-ζ-z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
      show (1-ζ-x)-(1-ζ-y)=y-x by ring,abs_sub_comm]
  simpa only [max_self] using! (left.min right).const_max 0

def repairedReturn (L R d k ε ζ : ℝ) (θ : Time) (D : ℂ) (z : ℝ) : ℂ :=
  ((L+(R-L)*z)/d) • D +
    (k*ε*θ.val*(1-θ.val)*returnTent ζ z) • Complex.I

theorem repairedReturn_lipschitz (L R k ε ζ : ℝ) {d₀ : ℝ}
    (dpos : 0<d₀) (M : ℝ≥0) {d : ℝ} (den : d₀≤d)
    (θ : Time) (D : ℂ) (bound : ‖D‖≤M) :
    LipschitzWith (Real.toNNReal (|R-L| * (M : ℝ)/d₀+|k*ε|/4))
      (repairedReturn L R d k ε ζ θ D) := by
  let A := k*ε*θ.val*(1-θ.val)
  have dpositive : 0<d := dpos.trans_le den
  have amplitude : |A|≤|k*ε|/4 := by
    have bp : 0≤θ.val*(1-θ.val) := mul_nonneg θ.property.1 (sub_nonneg.mpr θ.property.2)
    have bu : θ.val*(1-θ.val)≤1/4 := by nlinarith [sq_nonneg (θ.val-1/2)]
    have eq : A=(k*ε)*(θ.val*(1-θ.val)) := by dsimp [A]; ring
    rw [eq,abs_mul,abs_of_nonneg bp]
    nlinarith [mul_le_mul_of_nonneg_left bu (abs_nonneg (k*ε))]
  have quotient : ‖D‖/d≤(M : ℝ)/d₀ := by
    exact div_le_div₀ M.coe_nonneg bound dpos den
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have tent : |returnTent ζ x-returnTent ζ y|≤|x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using! (returnTent_lipschitz ζ).dist_le_mul x y
  have first : ‖(((L+(R-L)*x)/d) • D)-(((L+(R-L)*y)/d) • D)‖ ≤
      (|R-L| * (M : ℝ)/d₀) * |x-y| := by
    rw [←sub_smul,norm_smul,Real.norm_eq_abs]
    have eq : (L+(R-L)*x)/d-(L+(R-L)*y)/d=(R-L)*(x-y)/d := by ring
    rw [eq,abs_div,abs_mul,abs_of_pos dpositive]
    calc
      _ = (|R-L| * |x-y|) * (‖D‖/d) := by ring
      _ ≤ (|R-L| * |x-y|) * ((M : ℝ)/d₀) :=
        mul_le_mul_of_nonneg_left quotient (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  have second : ‖(A*returnTent ζ x) • Complex.I-(A*returnTent ζ y) • Complex.I‖ ≤
      (|k*ε|/4) * |x-y| := by
    rw [←sub_smul,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,
      ←mul_sub,abs_mul]
    exact mul_le_mul amplitude tent (abs_nonneg _) (by positivity)
  have equation : repairedReturn L R d k ε ζ θ D x-repairedReturn L R d k ε ζ θ D y=
      ((((L+(R-L)*x)/d) • D)-(((L+(R-L)*y)/d) • D))+
        ((A*returnTent ζ x) • Complex.I-(A*returnTent ζ y) • Complex.I) := by
    dsimp [repairedReturn,A]
    abel
  rw [dist_eq_norm,equation]
  apply (norm_add_le _ _).trans
  apply (add_le_add first second).trans
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)

def slabInverseLinear (shear L R : ℝ) : (ℝ × ℂ) →L[ℝ] Space :=
  ({ toFun := fun z => !₂[(R-L)*z.1-shear*z.2.re,z.2.re,z.2.im]
     map_add' := by
       intro u v
       ext j
       fin_cases j <;> simp [PiLp.add_apply] <;> ring
     map_smul' := by
       intro c u
       ext j
       fin_cases j <;> simp [PiLp.smul_apply,smul_eq_mul] <;> ring } :
    (ℝ × ℂ) →ₗ[ℝ] Space).toContinuousLinearMap

theorem sourceSlab_graph_lipschitz (shear L R : ℝ) (gap : L<R)
    {q : ℝ → ℂ} {C : ℝ≥0} (lip : LipschitzWith C q) :
    LipschitzWith (‖slabInverseLinear shear L R‖₊*max 1 C)
      (fun z => (sourceSlabChart shear L R gap).symm (z,q z)) := by
  have pair : LipschitzWith (max 1 C) (fun z => (z,q z)) :=
    LipschitzWith.id.prodMk lip
  have linear := (slabInverseLinear shear L R).lipschitz.comp pair
  have constant : LipschitzWith (0:ℝ≥0) (fun _ : ℝ => toSpace (L,0,0)) :=
    LipschitzWith.const _
  convert! constant.add linear using 1
  · simp
  · funext z
    ext j
    fin_cases j <;> simp [sourceSlabChart,slabInverseLinear,toSpace,PiLp.add_apply] <;> ring

end
end Trefoil.Cone
