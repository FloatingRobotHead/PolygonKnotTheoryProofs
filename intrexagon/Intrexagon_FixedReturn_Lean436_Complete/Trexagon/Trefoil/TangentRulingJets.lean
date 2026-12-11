import TrexagonCompat
import Trefoil.RulingSpeeds
import Trefoil.Planarity

namespace Trefoil
open Set Metric Filter
open scoped Topology
noncomputable section

private theorem triple_independent {v w j : Space} (nz : binormalForm v w j ≠ 0) :
    LinearIndependent ℝ ![v,w,j] := by
  have self₁ (a b : Space) : binormalForm a b a=0 := by unfold binormalForm; simp; ring
  have self₂ (a b : Space) : binormalForm a b b=0 := by unfold binormalForm; simp; ring
  have cyc (a b c : Space) : binormalForm b c a=binormalForm a b c := by unfold binormalForm; simp; ring
  apply Fintype.linearIndependent_iff.mpr
  intro g eq
  rw [Fin.sum_univ_three] at eq
  change g 0 • v + g 1 • w + g 2 • j=0 at eq
  have entry (N : Space →L[ℝ] ℝ) : g 0 * N v + g 1 * N w + g 2 * N j = 0 := by
    simpa using! congrArg N eq
  intro i
  fin_cases i
  · have h := entry (binormalForm w j)
    simpa [self₁,self₂,cyc v w j,nz] using! h
  · have h := entry (binormalForm j v)
    simpa [self₁,self₂,cyc w j v,cyc v w j,nz] using! h
  · have h := entry (binormalForm v w)
    simpa [self₁,self₂,nz] using! h

structure TangentJetFrame (K : AnalyticKnot) (b : ℝ) where
  frame : Space ≃L[ℝ] (Fin 3 → ℝ)
  tangent : frame (deriv K.curve b) = ![1,0,0]
  acceleration : frame (deriv (deriv K.curve) b) = ![0,1,0]
  jerk : frame (deriv (deriv (deriv K.curve)) b) = ![0,0,1]
  orders : ∀ j : Fin 3,
    let f := fun s => frame (K.curve s-K.curve b) j
    ∃ an : AnalyticAt ℝ f b, an.order=(j.val+1 : ℕ)

theorem tangent_jet_frame (K : AnalyticKnot) (b : ℝ) (nz : torsionNumerator K b ≠ 0) :
    Nonempty (TangentJetFrame K b) := by
  let V := deriv K.curve
  let W := deriv V
  let J := deriv W
  let v : Fin 3 → Space := ![V b,W b,J b]
  have ind : LinearIndependent ℝ v := triple_independent nz
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let F : Space ≃L[ℝ] (Fin 3 → ℝ) := basis.equivFunL
  have coord (i j : Fin 3) : F (v i) j = if i=j then 1 else 0 := by
    rw [←bv]; change basis.repr (basis i) j = _; simp [Finsupp.single_apply]
  have fc (i : Fin 3) : F (v i) = Pi.single i 1 := by ext j; simp [coord,Pi.single_apply,eq_comm]
  refine ⟨⟨F,?_,?_,?_,?_⟩⟩
  · change F (v 0)=_; rw [fc]; ext j; fin_cases j <;> rfl
  · change F (v 1)=_; rw [fc]; ext j; fin_cases j <;> rfl
  · change F (v 2)=_; rw [fc]; ext j; fin_cases j <;> rfl
  · intro j
    let N := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp F.toContinuousLinearMap
    let f (s : ℝ) := N (K.curve s-K.curve b)
    have d₁ : deriv f = fun s => N (V s) := by
      funext s; exact (N.hasFDerivAt.comp_hasDerivAt s ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
    have d₂ : deriv (deriv f) = fun s => N (W s) := by
      rw [d₁]; funext s; exact (N.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).deriv.differentiableAt.hasDerivAt).deriv
    have d₃ : deriv (deriv (deriv f)) b=N (J b) := by
      rw [d₂]; exact (N.hasFDerivAt.comp_hasDerivAt b (K.analytic b trivial).deriv.deriv.differentiableAt.hasDerivAt).deriv
    have h₁ : N (V b) = if (0:Fin 3)=j then 1 else 0 := coord 0 j
    have h₂ : N (W b) = if (1:Fin 3)=j then 1 else 0 := coord 1 j
    have h₃ : N (J b) = if (2:Fin 3)=j then 1 else 0 := coord 2 j
    have h0 : iteratedDeriv 0 f b=0 := by simp [f]
    have h1 : iteratedDeriv 1 f b = if (0:Fin 3)=j then 1 else 0 := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero,d₁] using! h₁
    have h2 : iteratedDeriv 2 f b = if (1:Fin 3)=j then 1 else 0 := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero,d₂] using! h₂
    have h3 : iteratedDeriv 3 f b = if (2:Fin 3)=j then 1 else 0 := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero,d₃] using! h₃
    refine ⟨radial_analytic K b b N,order_of_first_derivative_term (f := f) _ ?_ ?_⟩
    · intro n hn
      have bound : n≤2 := by omega
      interval_cases n
      · exact h0
      · rw [h1,if_neg]; intro eq; subst j; norm_num at hn
      · rw [h2,if_neg]; intro eq; subst j; norm_num at hn
    · fin_cases j
      · change iteratedDeriv 1 f b ≠ 0; rw [h1]; norm_num
      · change iteratedDeriv 2 f b ≠ 0; rw [h2]; norm_num
      · change iteratedDeriv 3 f b ≠ 0; rw [h3]; norm_num <;> decide

theorem generic_tangent_torsion (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → ∀ b ∈ Icc a (a+1),
      endpointTangent K a b → torsionNumerator K b ≠ 0 := by
  let flat := {b ∈ Icc (0:ℝ) 2 | torsionNumerator K b=0}
  let hits (b : ℝ) := {a ∈ Icc (0:ℝ) 1 | ∃ c : ℝ, K.curve a=K.curve b + c • deriv K.curve b}
  refine ⟨⋃ b ∈ flat, hits b,(finite_flat_parameters K (nonplanar_has_ordinary_point K np) 0 2).biUnion
    (fun b _ => finite_line_hits K _ _ _ _),?_⟩
  rintro a ha avoid b hb ⟨s,eq⟩ zero
  apply avoid
  refine mem_iUnion₂.mpr ⟨b,⟨⟨ha.1.trans hb.1,by linarith [hb.2,ha.2]⟩,zero⟩,Ico_subset_Icc_self ha,-s,?_⟩
  rw [neg_smul,←eq]; abel

end
end Trefoil
