import TrexagonCompat
import Trefoil.SelectedContact
import Trefoil.RulingKinematics

namespace Trefoil
open Set Filter
open scoped Topology

theorem transverse_ruling_rank {A B P D : Space} {v e u k : ℝ} (other : v ≠ 1)
    (ind : ∀ x y z : ℝ, x • B + y • P + z • D = 0 → x=0 ∧ y=0 ∧ z=0)
    (velocity : u • P = (1-v) • A + v • (e • B) + k • D) :
    LinearIndependent ℝ ![A,e • B,D] ↔ u ≠ 0 ∧ e ≠ 0 := by
  have nv : 1-v ≠ 0 := sub_ne_zero.mpr other.symm
  constructor
  · intro rank
    constructor
    · rintro rfl
      have rel := Fintype.linearIndependent_iff.mp rank ![1-v,v,k] (by
        rw [Fin.sum_univ_three]
        simpa using! velocity.symm)
      exact nv (rel 0)
    · rintro rfl
      exact (by simpa using! rank.ne_zero (1:Fin 3))
  · rintro ⟨nu,ne⟩
    apply Fintype.linearIndependent_iff.mpr
    intro c rel
    rw [Fin.sum_univ_three] at rel
    change c 0 • A + c 1 • (e • B) + c 2 • D = 0 at rel
    have eq : (((1-v)*c 1 - c 0*v)*e) • B + (c 0*u) • P + ((1-v)*c 2 - c 0*k) • D = 0 := by
      calc
        _ = (1-v) • (c 0 • A + c 1 • (e • B) + c 2 • D) +
              c 0 • (u • P - ((1-v) • A + v • (e • B) + k • D)) := by module
        _ = 0 := by rw [rel,velocity,sub_self,smul_zero,smul_zero,add_zero]
    obtain ⟨h₁,h₀,h₂⟩ := ind _ _ _ eq
    have z₀ := (mul_eq_zero.mp h₀).resolve_right nu
    rw [z₀,zero_mul,sub_zero] at h₁ h₂
    have z₁ := (mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right ne)).resolve_left nv
    have z₂ := (mul_eq_zero.mp h₂).resolve_left nv
    intro j
    fin_cases j <;> assumption

theorem RegularRulingSpeeds.transverse_rank_cases {K : AnalyticKnot} {a : ℝ}
    (regular : RegularRulingSpeeds K a) (b : ℝ → Space) (an : AnalyticAt ℝ b a)
    (nz : b a 2 ≠ 0) (other : b a 2 ≠ 1) (tr : transverseHit K a (b a 0) (b a 1))
    (inc : ∀ᶠ s in 𝓝 a, K.curve (b s 1) = edge (K.curve s) (K.curve (b s 0)) (b s 2)) :
    let A := deriv K.curve a
    let B := deriv (fun s => b s 0) a • deriv K.curve (b a 0)
    let D := K.curve (b a 0) - K.curve a
    LinearIndependent ℝ ![A,B,D] ∨ (∀ᶠ s in 𝓝 a, b s 0 = b a 0) ∨
      ((∀ᶠ s in 𝓝 a, b s 1 = b a 1) ∧ ∃ k : ℝ, (1-b a 2) • A + b a 2 • B = k • D) := by
  have derivs (j : Fin 3) : DifferentiableAt ℝ (fun s => b s j) a :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).analyticAt _).comp an).differentiableAt
  have eq := moving_line_tangent_equation K (derivs 0) (derivs 1) (derivs 2) inc
  have speeds := regular b an.continuousAt nz tr inc
  rcases speeds 0 with endpoint|stationary
  · by_cases moves : deriv (fun s => b s 1) a = 0
    · refine Or.inr (.inr ⟨(speeds 1).resolve_left (not_not.mpr moves),-deriv (fun s => b s 2) a,?_⟩)
      rw [moves,zero_smul] at eq
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left eq.symm
    · exact Or.inl ((transverse_ruling_rank other tr eq).mpr ⟨moves,endpoint⟩)
  · exact Or.inr (.inl stationary)

namespace OneHole.Extraction

theorem selected_loss_with_regular_ruling_speeds (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ skip ∧ Exposed K a ∧ RegularRulingSpeeds K a ∧
      (∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)) ∧
      ∃ t ∈ Ioo a (a+1), contact K a t ∧ ∃ i ∈ physicalSites K a t,
        LossAtAllScales K a t i ∧ (supportingLineHits K a t a (a+1)).Finite ∧ TracksTransverseHits K a t := by
  obtain ⟨bad,hb,valid⟩ := generic_regular_ruling_speeds K
  obtain ⟨a,ia,out,ex,_,fans,t,it,ct,i,site,loss,fin,_,tracks⟩ :=
    selected_loss_with_line_data K knotted (skip ∪ bad) (small.union hb)
  exact ⟨a,ia,fun h => out (.inl h),ex,valid a (fun h => out (.inr h)),fans,t,it,ct,i,site,loss,fin,tracks⟩

end OneHole.Extraction
end Trefoil
