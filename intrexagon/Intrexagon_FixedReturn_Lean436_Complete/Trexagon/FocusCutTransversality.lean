import TrexagonCompat
import FocusCutContinuation
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 500000

def cutPencilNormal (ψ : ℝ → ℝ) (θ ψ' : ℝ) : CutPoint →L[ℝ] ℝ where
  toFun v := v.2.2-ψ θ*v.1-ψ'*(v.2.1-θ*v.1)
  map_add' v w := by dsimp; ring
  map_smul' c v := by dsimp; ring
  cont := by fun_prop

theorem cutPencilNormal_apply (ψ : ℝ → ℝ) (θ ψ' : ℝ) (v : CutPoint) :
    cutPencilNormal ψ θ ψ' v=v.2.2-ψ θ*v.1-ψ'*(v.2.1-θ*v.1) := rfl

theorem cutPencilNormal_outer (d ψ : ℝ → ℝ) (θ ψ' : ℝ) :
    cutPencilNormal ψ θ ψ' (outerPoint d ψ θ)=0 := by
  simp only [cutPencilNormal_apply,outerPoint]
  ring

theorem outerPoint_hasDerivAt {d ψ : ℝ → ℝ} {θ d' ψ' : ℝ}
    (dd : HasDerivAt d d' θ) (dp : HasDerivAt ψ ψ' θ) :
    HasDerivAt (outerPoint d ψ)
      (d',d'*θ+d θ,d'*ψ θ+d θ*ψ') θ := by
  simpa only [outerPoint,mul_one] using!
    dd.prodMk ((dd.mul (hasDerivAt_id θ)).prodMk (dd.mul dp))

theorem cutPencilNormal_outer_derivative {d ψ : ℝ → ℝ} {θ d' ψ' : ℝ}
    (dd : HasDerivAt d d' θ) (dp : HasDerivAt ψ ψ' θ) :
    cutPencilNormal ψ θ ψ' (deriv (outerPoint d ψ) θ)=0 := by
  rw [(outerPoint_hasDerivAt dd dp).deriv,cutPencilNormal_apply]
  ring

private theorem cutLinear_derivative (a b k : ℝ) :
    HasDerivAt (cutLinear a b) (b-a) k := by
  convert! (((hasDerivAt_const k (1:ℝ)).sub (hasDerivAt_id k)).mul_const a).add
    ((hasDerivAt_id k).mul_const b) using 1
  simp [cutLinear,sub_eq_add_neg,add_comm]

theorem cut_residual_derivative_normal (A B : CutPoint) {ψ : ℝ → ℝ}
    {θ ψ' k : ℝ} (xn : cutLinear A.1 B.1 k≠0)
    (ratio : θ=cutLinear A.2.1 B.2.1 k/cutLinear A.1 B.1 k)
    (dp : HasDerivAt ψ ψ' θ) :
    HasDerivAt
      (fun v => cutLinear A.2.2 B.2.2 v-cutPencilHeight A.1 B.1 A.2.1 B.2.1 ψ v)
      (cutPencilNormal ψ θ ψ' (B-A)) k := by
  have dx := cutLinear_derivative A.1 B.1 k
  have dy := cutLinear_derivative A.2.1 B.2.1 k
  have dz := cutLinear_derivative A.2.2 B.2.2 k
  have pd : HasDerivAt ψ ψ' (cutLinear A.2.1 B.2.1 k/cutLinear A.1 B.1 k) := by
    rwa [←ratio]
  have derivative := dz.sub (dx.mul (pd.comp k (dy.div dx xn)))
  change HasDerivAt
    (fun v => cutLinear A.2.2 B.2.2 v-cutPencilHeight A.1 B.1 A.2.1 B.2.1 ψ v)
    ((B.2.2-A.2.2)-((B.1-A.1)*ψ (cutLinear A.2.1 B.2.1 k/cutLinear A.1 B.1 k)+
      cutLinear A.1 B.1 k*(ψ'*(((B.2.1-A.2.1)*cutLinear A.1 B.1 k-
        cutLinear A.2.1 B.2.1 k*(B.1-A.1))/(cutLinear A.1 B.1 k)^2)))) k at derivative
  convert! derivative using 1
  rw [cutPencilNormal_apply,ratio]
  change B.2.2-A.2.2-ψ (cutLinear A.2.1 B.2.1 k/cutLinear A.1 B.1 k)*(B.1-A.1)-
    ψ'*((B.2.1-A.2.1)-(cutLinear A.2.1 B.2.1 k/cutLinear A.1 B.1 k)*(B.1-A.1)) = _
  field_simp [xn] <;> ring
theorem cut_transverse_of_residual_derivative (A B : CutPoint) {d ψ : ℝ → ℝ}
    {θ d' ψ' k w : ℝ} (dd : HasDerivAt d d' θ) (dp : HasDerivAt ψ ψ' θ)
    (dn : d θ≠0) (xn : cutLinear A.1 B.1 k≠0)
    (contact : cutMix A B k=w • outerPoint d ψ θ)
    (slope : deriv (fun v => cutLinear A.2.2 B.2.2 v-
      cutPencilHeight A.1 B.1 A.2.1 B.2.1 ψ v) k≠0) :
    LinearIndependent ℝ ![deriv (outerPoint d ψ) θ,B-A,outerPoint d ψ θ] := by
  have ex := congrArg Prod.fst contact
  have ey := congrArg (fun v : CutPoint => v.2.1) contact
  change cutLinear A.1 B.1 k=w*d θ at ex
  change cutLinear A.2.1 B.2.1 k=w*(d θ*θ) at ey
  have ratio : θ=cutLinear A.2.1 B.2.1 k/cutLinear A.1 B.1 k := by
    apply (eq_div_iff xn).mpr
    rw [ex,ey]
    ring
  have normalCut : cutPencilNormal ψ θ ψ' (B-A)≠0 := by
    rwa [←(cut_residual_derivative_normal A B xn ratio dp).deriv]
  apply Fintype.linearIndependent_iff.mpr
  intro c sum i
  simp only [Fin.sum_univ_three] at sum
  change c 0 • deriv (outerPoint d ψ) θ+c 1 • (B-A)+c 2 • outerPoint d ψ θ=0 at sum
  have normal := congrArg (cutPencilNormal ψ θ ψ') sum
  simp only [map_add,map_smul,cutPencilNormal_outer_derivative dd dp,
    cutPencilNormal_outer,smul_zero,zero_add,add_zero,map_zero,smul_eq_mul,mul_zero] at normal
  have middle : c 1=0 := (mul_eq_zero.mp normal).resolve_right normalCut
  rw [middle,zero_smul,add_zero] at sum
  have xeq := congrArg Prod.fst sum
  have yeq := congrArg (fun v : CutPoint => v.2.1) sum
  rw [(outerPoint_hasDerivAt dd dp).deriv] at xeq yeq
  change c 0*d'+c 2*d θ=0 at xeq
  change c 0*(d'*θ+d θ)+c 2*(d θ*θ)=0 at yeq
  have firstProduct : c 0*d θ=0 := by linear_combination yeq-θ*xeq
  have first : c 0=0 := (mul_eq_zero.mp firstProduct).resolve_right dn
  have lastProduct : c 2*d θ=0 := by simpa only [first,zero_mul,zero_add] using! xeq
  have last : c 2=0 := (mul_eq_zero.mp lastProduct).resolve_right dn
  fin_cases i
  · exact first
  · exact middle
  · exact last

theorem regularized_cut_transverse {xa xb ya yb za zb h δ k θ w d' ψ' : ℝ}
    {d ψ : ℝ → ℝ} (dd : HasDerivAt d d' θ) (dp : HasDerivAt ψ ψ' θ)
    (dn : d θ≠0) (xn : cutLinear xa xb k≠0)
    (contact : cutMix (xa,ya,za-δ*h) (xb,yb,zb+δ*h) k=w • outerPoint d ψ θ)
    (slope : deriv (regularizedCutResidual xa xb ya yb za zb h ψ δ) k≠0) :
    LinearIndependent ℝ ![deriv (outerPoint d ψ) θ,
      (xb,yb,zb+δ*h)-(xa,ya,za-δ*h),outerPoint d ψ θ] :=
  cut_transverse_of_residual_derivative (xa,ya,za-δ*h) (xb,yb,zb+δ*h)
    dd dp dn xn contact slope

private theorem independent_of_first_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v w z : E} {s : ℝ} (ind : LinearIndependent ℝ ![s • v,w,z]) :
    LinearIndependent ℝ ![v,w,z] := by
  have sn : s≠0 := by
    intro zero
    have nz := ind.ne_zero 0
    simp only [Matrix.cons_val_zero,zero,zero_smul,ne_eq,not_true_eq_false] at nz
  apply Fintype.linearIndependent_iff.mpr
  intro c sum i
  simp only [Fin.sum_univ_three] at sum
  change c 0 • v+c 1 • w+c 2 • z=0 at sum
  have scaled : c 0 • (s • v)+(s*c 1) • w+(s*c 2) • z=0 := by
    calc _ = s • (c 0 • v+c 1 • w+c 2 • z) := by module
         _ = 0 := by rw [sum,smul_zero]
  have all := Fintype.linearIndependent_iff.mp ind ![c 0,s*c 1,s*c 2]
    (by simpa only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] using! scaled)
  fin_cases i
  · exact all 0
  · exact (mul_eq_zero.mp (all 1)).resolve_left sn
  · exact (mul_eq_zero.mp (all 2)).resolve_left sn

theorem source_reparameterized_transversality
    (F : Space ≃L[ℝ] CutPoint) (g : ℝ → Space) (u d ψ : ℝ → ℝ)
    (anchor A B : Space) {θ s : ℝ} {v : Space}
    (du : HasDerivAt u s θ) (dg : HasDerivAt g v (u θ))
    (agree : outerPoint d ψ=ᶠ[𝓝 θ] fun q => F (g (u q)-anchor))
    (ind : LinearIndependent ℝ ![deriv (outerPoint d ψ) θ,F (B-A),outerPoint d ψ θ]) :
    LinearIndependent ℝ ![v,B-A,g (u θ)-anchor] := by
  have derivative : deriv (outerPoint d ψ) θ=s • F v := by
    rw [agree.deriv_eq]
    simpa only [map_smul] using!
      (F.hasFDerivAt.comp_hasDerivAt θ ((dg.scomp θ du).sub_const anchor)).deriv
  have value : outerPoint d ψ θ=F (g (u θ)-anchor) := agree.self_of_nhds
  rw [derivative,value] at ind
  have imageIndependent := independent_of_first_smul ind
  apply LinearIndependent.of_comp F.toLinearMap
  convert! imageIndependent using 1
  funext i
  fin_cases i <;> rfl

end
end Trefoil.MovingFocus
