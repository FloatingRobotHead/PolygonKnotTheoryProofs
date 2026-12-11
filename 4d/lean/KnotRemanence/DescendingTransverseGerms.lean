module
public import KnotRemanence.DescendingCrossingChart
public import KnotRemanence.LongCutSigns
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
@[expose] public section
namespace KnotRemanence
open Set Filter Topology
noncomputable section

/-- The two oriented tangent vectors form a coordinate system at a transverse crossing. -/
def crossingTangentFrame (u v : ProjectionPlane) (h : pullPlaneDet u v ≠ 0) :
    ProjectionPlane ≃L[ℝ] ProjectionPlane where
  toFun x := (x.1*u.1+x.2*v.1,x.1*u.2+x.2*v.2)
  invFun y := ((y.1*v.2-y.2*v.1)/pullPlaneDet u v,
    (u.1*y.2-u.2*y.1)/pullPlaneDet u v)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring
  left_inv x := by ext <;> dsimp <;> field_simp <;> unfold pullPlaneDet <;> ring
  right_inv y := by ext <;> dsimp <;> field_simp <;> unfold pullPlaneDet <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem crossingTangentFrame_det (u v : ProjectionPlane) (h : pullPlaneDet u v ≠ 0)
    (p q : ProjectionPlane) :
    pullPlaneDet (crossingTangentFrame u v h p) (crossingTangentFrame u v h q) =
      pullPlaneDet u v * pullPlaneDet p q := by
  change (p.1*u.1+p.2*v.1)*(q.1*u.2+q.2*v.2) -
    (p.1*u.2+p.2*v.2)*(q.1*u.1+q.2*v.1) = (u.1*v.2-u.2*v.1)*(p.1*q.2-p.2*q.1)
  ring

/-- In oriented branch parameters the axes of this chart *are* the two
given branches. It permits vertical tangents and nonlinear arc germs. -/
theorem transverse_branch_chart (f g : ℝ → ProjectionPlane) (s t : ℝ) (u v : ProjectionPlane)
    (hf : HasStrictDerivAt f u s) (hg : HasStrictDerivAt g v t)
    (he : f s = g t) (hd : pullPlaneDet u v ≠ 0) :
    ∃ C : OpenPartialHomeomorph ProjectionPlane ProjectionPlane,
      (s,t) ∈ C.source ∧ C (s,t) = f s ∧
      (∀ x, C (x,t) = f x) ∧ (∀ y, C (s,y) = g y) ∧
      HasStrictFDerivAt (C : ProjectionPlane → ProjectionPlane)
        (crossingTangentFrame u v hd : ProjectionPlane →L[ℝ] ProjectionPlane) (s,t) := by
  let F (z : ProjectionPlane) := f z.1 + g z.2 - g t
  have hF : HasStrictFDerivAt F (crossingTangentFrame u v hd : ProjectionPlane →L[ℝ] ProjectionPlane) (s,t) := by
    apply (((hf.hasStrictFDerivAt.comp (s,t) hasStrictFDerivAt_fst).add
      (hg.hasStrictFDerivAt.comp (s,t) hasStrictFDerivAt_snd)).sub_const (g t)).congr_fderiv
    ext <;> simp [crossingTangentFrame]
  let C := hF.toOpenPartialHomeomorph F
  refine ⟨C,hF.mem_toOpenPartialHomeomorph_source,?_,?_,?_,hF⟩
  · exact add_sub_cancel_right _ _
  · intro x
    exact add_sub_cancel_right _ _
  · intro y
    change f s + g y - g t = g y
    rw [he]
    abel

/-- A local change of coordinates carries both branches of one crossing
onto the corresponding parametrized branches of a second crossing. -/
theorem transverse_branch_comparison (f g p q : ℝ → ProjectionPlane) (s t : ℝ)
    (u v a b : ProjectionPlane)
    (hf : HasStrictDerivAt f u s) (hg : HasStrictDerivAt g v t)
    (hp : HasStrictDerivAt p a s) (hq : HasStrictDerivAt q b t)
    (hfg : f s = g t) (hpq : p s = q t) (hsgn : 0 < pullPlaneDet u v * pullPlaneDet a b) :
    ∃ H : OpenPartialHomeomorph ProjectionPlane ProjectionPlane,
      f s ∈ H.source ∧ H (f s) = p s ∧
      (∀ᶠ x in 𝓝 s, f x ∈ H.source ∧ H (f x) = p x) ∧
      (∀ᶠ y in 𝓝 t, g y ∈ H.source ∧ H (g y) = q y) ∧
      ∃ T : ProjectionPlane ≃L[ℝ] ProjectionPlane,
        HasStrictFDerivAt (H : ProjectionPlane → ProjectionPlane) (T : ProjectionPlane →L[ℝ] ProjectionPlane) (f s) ∧
        ∀ l m, 0 < pullPlaneDet l m → 0 < pullPlaneDet (T l) (T m) := by
  have hn := (mul_ne_zero_iff.mp (ne_of_gt hsgn))
  obtain ⟨C,hC,hC₀,hCf,hCg,hCd⟩ := transverse_branch_chart f g s t u v hf hg hfg hn.1
  obtain ⟨D,hD,hD₀,hDp,hDq,hDd⟩ := transverse_branch_chart p q s t a b hp hq hpq hn.2
  let H := C.symm.trans D
  have hCD {z : ProjectionPlane} (hz : z ∈ C.source ∩ D.source) :
      C z ∈ H.source ∧ H (C z) = D z := by
    refine ⟨⟨C.map_source hz.1,?_⟩,?_⟩
    · change C.symm (C z) ∈ D.source
      simpa only [C.left_inv hz.1] using hz.2
    · change D (C.symm (C z)) = D z
      rw [C.left_inv hz.1]
  have hnh := (C.open_source.inter D.open_source).mem_nhds (⟨hC,hD⟩ : (s,t) ∈ C.source ∩ D.source)
  have h₁ : ∀ᶠ x in 𝓝 s, (x,t) ∈ C.source ∩ D.source :=
    (continuous_id.prodMk continuous_const).continuousAt hnh
  have h₂ : ∀ᶠ y in 𝓝 t, (s,y) ∈ C.source ∩ D.source :=
    (continuous_const.prodMk continuous_id).continuousAt hnh
  let U := crossingTangentFrame u v hn.1
  let V := crossingTangentFrame a b hn.2
  let T := U.symm.trans V
  refine ⟨H,hC₀ ▸ (hCD ⟨hC,hD⟩).1,hC₀ ▸ (hCD ⟨hC,hD⟩).2.trans hD₀,?_,?_,T,?_,?_⟩
  · filter_upwards [h₁] with x hx
    simpa only [hCf,hDp] using hCD hx
  · filter_upwards [h₂] with y hy
    simpa only [hCg,hDq] using hCD hy
  · have hInv := C.hasStrictFDerivAt_symm (f' := U) (C.map_source hC)
        (by simpa only [C.left_inv hC] using hCd)
    rw [hC₀] at hInv
    have hcenter : C.symm (f s) = (s,t) := hC₀ ▸ C.left_inv hC
    exact (hcenter.symm ▸ hDd).comp (f s) hInv
  · intro l m hm
    have huv := crossingTangentFrame_det u v hn.1 (U.symm l) (U.symm m)
    change pullPlaneDet (U (U.symm l)) (U (U.symm m)) = _ at huv
    rw [U.apply_symm_apply,U.apply_symm_apply] at huv
    change 0 < pullPlaneDet (V (U.symm l)) (V (U.symm m))
    rw [crossingTangentFrame_det]
    rcases mul_pos_iff.mp hsgn with h | h
    · exact mul_pos h.2 ((mul_pos_iff_of_pos_left h.1).mp (huv ▸ hm))
    · exact mul_pos_of_neg_of_neg h.2 (neg_of_mul_pos_right (huv ▸ hm) h.1.le)
end
end KnotRemanence
