import TrexagonCompat
import Trefoil.EndpointTangents
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace Trefoil
open Set Filter
open scoped Topology

def transverseHit (K : AnalyticKnot) (a t u : ℝ) : Prop :=
  ∀ x y z : ℝ, x • deriv K.curve t + y • deriv K.curve u + z • (K.curve t-K.curve a)=0 →
    x=0 ∧ y=0 ∧ z=0

theorem transverse_hit_isolated (K : AnalyticKnot) {a : ℝ} {p : Space}
    (positive : p 2≠0)
    (hit : K.curve (p 1)=edge (K.curve a) (K.curve (p 0)) (p 2))
    (indep : transverseHit K a (p 0) (p 1)) :
    ∀ᶠ q in 𝓝 p, K.curve (q 1)=edge (K.curve a) (K.curve (q 0)) (q 2) → q=p := by
  let F (q : Space) := K.curve (q 1)-K.curve a - q 2 • (K.curve (q 0)-K.curve a)
  have zero (q : Space) (H : K.curve (q 1)=edge (K.curve a) (K.curve (q 0)) (q 2)) : F q=0 := by
    dsimp [F];rw [H];unfold edge; module
  let P (j : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) j
  have dK (s) : HasStrictDerivAt K.curve (deriv K.curve s) s :=
    ((K.analytic s trivial).contDiffAt (n := 1)).hasStrictDerivAt_deriv (by norm_num)
  let D (j : Fin 3) := ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv K.curve (p j))).comp (P j)
  have dcoord (j : Fin 3) : HasStrictFDerivAt (fun q : Space => K.curve (q j)) (D j) p :=
    (dK (p j)).hasStrictFDerivAt.comp p (P j).hasStrictFDerivAt
  let A := D 1 - (p 2 • D 0 + (P 2).smulRight (K.curve (p 0)-K.curve a))
  have dF : HasStrictFDerivAt F A p := ((dcoord 1).sub_const _).sub
    ((P 2).hasStrictFDerivAt.smul ((dcoord 0).sub_const _))
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change v 1 • deriv K.curve (p 1) -
      (p 2 • (v 0 • deriv K.curve (p 0)) + v 2 • (K.curve (p 0)-K.curve a)) = 0 at hv
    have eq : (-(p 2*v 0)) • deriv K.curve (p 0) + v 1 • deriv K.curve (p 1) +
        (-v 2) • (K.curve (p 0)-K.curve a)=0 := by
      rw [neg_smul,neg_smul,mul_smul]; abel_nf at hv ⊢; exact hv
    obtain ⟨x,y,z⟩ := indep _ _ _ eq
    have x0 := (mul_eq_zero.mp (neg_eq_zero.mp x)).resolve_left positive
    ext j; fin_cases j <;> first | exact x0 | exact y | exact neg_eq_zero.mp z
  let iso := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt F iso.toContinuousLinearMap p := dF
  let e := strict.toOpenPartialHomeomorph F
  have ep : p∈e.source := strict.mem_toOpenPartialHomeomorph_source
  filter_upwards [e.open_source.mem_nhds ep] with q hq h
  exact e.injOn hq ep ((zero q h).trans (zero p hit).symm)

end Trefoil
