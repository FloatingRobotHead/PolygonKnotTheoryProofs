import TrexagonCompat
import Trefoil.ContactFiniteness

namespace Trefoil
open Set Filter
open scoped Topology

noncomputable def binormalForm (v w : Space) : Space →L[ℝ] ℝ :=
  (v 1*w 2-v 2*w 1) • EuclideanSpace.proj 0 +
  (v 2*w 0-v 0*w 2) • EuclideanSpace.proj 1 +
  (v 0*w 1-v 1*w 0) • EuclideanSpace.proj 2

private theorem form_apply (v w x : Space) : binormalForm v w x =
    (v 1*w 2-v 2*w 1)*x 0 + (v 2*w 0-v 0*w 2)*x 1 + (v 0*w 1-v 1*w 0)*x 2 := rfl

noncomputable def torsionNumerator (K : AnalyticKnot) (t : ℝ) : ℝ :=
  binormalForm (deriv K.curve t) (deriv (deriv K.curve) t) (deriv (deriv (deriv K.curve)) t)

theorem torsionNumerator_analytic (K : AnalyticKnot) (b : ℝ) : AnalyticAt ℝ (torsionNumerator K) b := by
  let V := deriv K.curve
  let W := deriv V
  let J := deriv W
  have v (i : Fin 3) : AnalyticAt ℝ (fun s => V s i) b :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt _ |>.comp (K.analytic b trivial).deriv
  have w (i : Fin 3) : AnalyticAt ℝ (fun s => W s i) b :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt _ |>.comp (K.analytic b trivial).deriv.deriv
  have j (i : Fin 3) : AnalyticAt ℝ (fun s => J s i) b :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt _ |>.comp (K.analytic b trivial).deriv.deriv.deriv
  exact (((((v 1).mul (w 2)).sub ((v 2).mul (w 1))).mul (j 0)).add
    ((((v 2).mul (w 0)).sub ((v 0).mul (w 2))).mul (j 1))).add
    ((((v 0).mul (w 1)).sub ((v 1).mul (w 0))).mul (j 2))

theorem odd_jet_at_ordinary_tangent (K : AnalyticKnot) {a b : ℝ}
    (tangent : endpointTangent K a b) (nonzero : torsionNumerator K b≠0) : oddRadialJet K a b := by
  obtain ⟨c,chord⟩ := tangent
  let v := deriv K.curve
  let w := deriv v
  let N := binormalForm (v b) (w b)
  let f (s : ℝ) := N (K.curve s-K.curve a)
  have d₁ : deriv f=fun s => N (v s) := by
    funext s; exact (N.hasFDerivAt.comp_hasDerivAt s ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
  have d₂ : deriv (deriv f)=fun s => N (w s) := by
    rw [d₁];funext s; exact (N.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).deriv.differentiableAt.hasDerivAt).deriv
  have d₃ : deriv (deriv (deriv f)) b=N (deriv w b) := by
    rw [d₂]; exact (N.hasFDerivAt.comp_hasDerivAt b (K.analytic b trivial).deriv.deriv.differentiableAt.hasDerivAt).deriv
  have nv : N (v b)=0 := by dsimp [N];rw [form_apply];ring
  have nw : N (w b)=0 := by dsimp [N];rw [form_apply];ring
  refine ⟨N,3,by decide,order_of_first_derivative_term (f := f) _ ?_ ?_⟩
  · intro j hj
    interval_cases j
    · change f b=0
      dsimp [f];rw [chord,map_smul];change c * N (v b)=0;rw [nv,mul_zero]
    · simpa [iteratedDeriv_succ,iteratedDeriv_zero,d₁] using! nv
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,d₂] using! nw
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,d₃] using! nonzero

theorem finite_flat_parameters (K : AnalyticKnot) (somewhere : ∃ t, torsionNumerator K t≠0)
    (l r : ℝ) : {t ∈ Icc l r | torsionNumerator K t=0}.Finite := by
  by_contra infiniteFlat
  obtain ⟨t,_,acc⟩ := (show {t ∈ Icc l r | torsionNumerator K t=0}.Infinite from infiniteFlat
    ).exists_accPt_of_subset_isCompact isCompact_Icc (fun _ h => h.1)
  have analytical : AnalyticOnNhd ℝ (torsionNumerator K) univ := fun x _ => torsionNumerator_analytic K x
  have all := analytical.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ t)
    ((frequently_mem_iff_neBot.mpr acc).mono fun _ h => h.2)
  obtain ⟨x,ne⟩ := somewhere
  exact ne (all (mem_univ x))

theorem generic_tangent_jets (K : AnalyticKnot) (somewhere : ∃ t, torsionNumerator K t≠0) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → ∀ b ∈ Ioo a (a+1),
      endpointTangent K a b → oddRadialJet K a b := by
  let F := {b ∈ Icc (0:ℝ) 2 | torsionNumerator K b=0}
  let H (b : ℝ) := {a ∈ Icc (0:ℝ) 1 | ∃ s : ℝ, K.curve a = K.curve b + s • deriv K.curve b}
  refine ⟨⋃ b ∈ F, H b,(finite_flat_parameters K somewhere 0 2).biUnion
    (fun b _ => finite_line_hits K _ _ _ _),?_⟩
  intro a ha avoid b hb tangent
  apply odd_jet_at_ordinary_tangent K tangent
  intro flat
  apply avoid
  obtain ⟨s,E⟩ := tangent
  refine mem_iUnion₂.mpr ⟨b,⟨⟨by linarith [ha.1,hb.1],by linarith [hb.2,ha.2]⟩,flat⟩,Ico_subset_Icc_self ha,-s,?_⟩
  rw [neg_smul,←E];abel

theorem finite_contacts_at_generic_anchor (K : AnalyticKnot) (somewhere : ∃ t, torsionNumerator K t≠0) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      (∀ b ∈ Ioo a (a+1), ∀ u ∈ Ioo a b, ∀ z ∈ Ioo (0:ℝ) 1,
        K.curve u=edge (K.curve a) (K.curve b) z → transverseHit K a b u) →
      {t ∈ Ioo a (a+1) | contact K a t}.Finite := by
  obtain ⟨bad,finite,jets⟩ := generic_tangent_jets K somewhere
  exact ⟨bad,finite,fun a ha good sup trans =>
    finite_contacts_of_transverse_and_odd_tangencies K ha sup (jets a ha good) trans⟩

end Trefoil
