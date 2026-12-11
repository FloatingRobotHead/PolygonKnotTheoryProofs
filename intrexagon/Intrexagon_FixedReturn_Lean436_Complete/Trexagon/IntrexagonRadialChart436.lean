import Trefoil.Statement
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! A full radial coordinate chart with prescribed unit depth. -/

namespace Trefoil.Intrexagon
open Set
noncomputable section

/-- A nonzero return direction has a full real/complex linear chart in which
its depth is one. This chooses coordinates, without any geometric hypothesis. -/
theorem normalized_radial_chart (v : Space) (nonzero : v≠0) :
    ∃ ρ : Space →L[ℝ] ℝ, ∃ P : Space →L[ℝ] ℂ,
      Function.Bijective (fun x => (ρ x,P x)) ∧ ρ v=1 := by
  classical
  obtain ⟨j,vj⟩ : ∃ j : Fin 3, v j≠0 := by
    by_contra! all
    exact nonzero (by ext j; exact all j)
  let e := Equiv.swap (0 : Fin 3) j
  let Q (k : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) (e k)
  let ρ : Space →L[ℝ] ℝ := (v j)⁻¹ • EuclideanSpace.proj j
  let P : Space →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Q 1).prod (Q 2))
  let F := ρ.prod P
  have injective : Function.Injective F := by
    intro x y eq
    have first := congrArg Prod.fst eq
    have last := congrArg (fun z : ℝ × ℂ => Complex.equivRealProdCLM z.2) eq
    have h0 : x (e 0)=y (e 0) := by
      have coord : (v j)⁻¹*x j=(v j)⁻¹*y j := first
      simpa [e] using (mul_left_cancel₀ (inv_ne_zero vj) coord)
    have h12 : (x (e 1),x (e 2))=(y (e 1),y (e 2)) := by
      simpa [F,P,Q] using last
    ext k
    obtain ⟨s,rfl⟩ := e.surjective k
    fin_cases s
    · exact h0
    · exact congrArg Prod.fst h12
    · exact congrArg Prod.snd h12
  have surjective : Function.Surjective F := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F.toLinearMap) ?_).mp injective
    have dim := Complex.equivRealProdCLM.toLinearEquiv.finrank_eq
    simpa [Space] using congrArg (1+·) dim.symm
  refine ⟨ρ,P,⟨injective,surjective⟩,?_⟩
  change (v j)⁻¹*v j=1
  exact inv_mul_cancel₀ vj

end
end Trefoil.Intrexagon
