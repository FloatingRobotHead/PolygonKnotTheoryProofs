module

public import KnotRemanence.PolygonDisplacement

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology NNReal
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I]

def vertexBasis (i j : I) : Fin 3 → ℝ := if j = i then fun _ => 1 else 0

/-- The vertex coordinates on a realized polygon sum to give every affine
interpolated displacement, including after the cyclic gluing. -/
theorem CyclicPolygon.realization_vertex_weights (P : CyclicPolygon I (Fin 3 → ℝ))
    (d : I → Fin 3 → ℝ) (x : CyclicEdgeDomain P.next) :
    (P.withPoints d).realization x =
      ∑ i : I, ((P.withPoints (vertexBasis i)).realization x 0) • d i := by
  refine Quotient.inductionOn x ?_
  rintro ⟨j,t⟩
  change (P.withPoints d).edgeEval (j,t) =
    ∑ i : I, ((P.withPoints (vertexBasis i)).edgeEval (j,t) 0) • d i
  simp only [CyclicPolygon.edgeEval,CyclicPolygon.withPoints,AffineMap.lineMap_apply_module,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum]
  have hw (j i : I) : vertexBasis i j 0 = (if i = j then 1 else 0) := by
    by_cases h : i = j <;> simp [vertexBasis,h,Ne.symm]
  simp [hw,ite_smul]

/-- Nearby vertex configurations have a single jointly continuous choice
of ambient homeomorphism, based at the initial polygon. -/
theorem CyclicPolygon.exists_local_ambient_family (P : CyclicPolygon I (Fin 3 → ℝ))
    (hp : P.HasSimpleEdges) :
    ∃ ε : ℝ, 0 < ε ∧
      let Q := {q : I → Fin 3 → ℝ // ∀ i, ‖q i-P.point i‖ ≤ ε}
      ∃ H : Q → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
        Continuous (fun z : Q × (Fin 3 → ℝ) => H z.1 z.2) ∧
        Continuous (fun z : Q × (Fin 3 → ℝ) => (H z.1).symm z.2) ∧
        ∀ q x, H q (P.realization x) = (P.withPoints q.val).realization x := by
  obtain ⟨C,hC,hbound⟩ := P.relative_displacement_bound hp
  let c : ℝ≥0 := ⟨C,hC.le⟩
  let w (i : I) (x : CyclicEdgeDomain P.next) :=
    (P.withPoints (vertexBasis i)).realization x 0
  have hrel (i : I) (x y : CyclicEdgeDomain P.next) :
      ‖w i x-w i y‖ ≤ C * ‖P.realization x-P.realization y‖ := by
    let q := P.point + vertexBasis i
    have hq : q-P.point = vertexBasis i := by dsimp [q]; abel
    have hq₀ (j : I) : ‖q j-P.point j‖ ≤ 1 := by
      change ‖(q-P.point) j‖ ≤ 1
      rw [hq]
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro k
      by_cases h : j = i <;> simp [vertexBasis,h]
    have hx (z : CyclicEdgeDomain P.next) :
        (P.withPoints q).realization z-P.realization z = (P.withPoints (vertexBasis i)).realization z := by
      refine Quotient.inductionOn z (fun a => ?_)
      change (P.withPoints q).edgeEval a-P.edgeEval a = (P.withPoints (vertexBasis i)).edgeEval a
      rw [P.edgeEval_displacement,hq]
    have h := hbound q 1 zero_le_one hq₀ x y
    rw [hx,hx,mul_one] at h
    exact (norm_le_pi_norm _ 0).trans h
  let d (i : I) := Function.extend P.realization (w i) 0
  have hd (i : I) : LipschitzOnWith c (d i) (range P.realization) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    simp only [d,(P.realization_injective hp).extend_apply,dist_eq_norm]
    exact hrel i x y
  choose W hW hWeq using fun i => (hd i).extend_real
  have hW' (i : I) (x : CyclicEdgeDomain P.next) :
      W i (P.realization x) = w i x :=
    (hWeq i (mem_range_self x)).symm.trans ((P.realization_injective hp).extend_apply _ _ _)
  let ε : ℝ := 1/(2*(Fintype.card I+1)*C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let Q := {q : I → Fin 3 → ℝ // ∀ i, ‖q i-P.point i‖ ≤ ε}
  let F (q : Q) (z : Fin 3 → ℝ) := ∑ i : I, W i z • (q.val i-P.point i)
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hk : k < 1 := by change (1/2:ℝ) < (1:ℝ); norm_num
  have hF : Continuous (fun z : Q × (Fin 3 → ℝ) => F z.1 z.2) := by
    apply continuous_finsetSum _
    intro i _
    exact ((hW i).continuous.comp continuous_snd).smul
      (((continuous_apply i).comp continuous_fst.subtype_val).sub continuous_const)
  have hl (q : Q) : LipschitzWith k (F q) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    change ‖(∑ i : I, W i x • (q.val i-P.point i))-
      (∑ i : I, W i y • (q.val i-P.point i))‖ ≤ (1/2:ℝ)*‖x-y‖
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    calc
      _ ≤ ∑ i : I, ‖(W i x-W i y) • (q.val i-P.point i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : I, (C*‖x-y‖)*ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul (lipschitzWith_iff_norm_sub_le.mp (hW i) x y) (q.property i)
          (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have he : 2*(Fintype.card I+1:ℝ)*C*ε = 1 := by dsimp [ε]; field_simp
        have hh : (Fintype.card I:ℝ)*C*ε ≤ 1/2 := by
          have hnn : 0 ≤ C*ε := mul_nonneg hC.le hε.le
          nlinarith
        calc
          _ = ((Fintype.card I:ℝ)*C*ε)*‖x-y‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  refine ⟨ε,hε,fun q => smallDisplacementHomeomorph hk (F q) (hl q),?_,?_,?_⟩
  · exact continuous_snd.add hF
  · exact smallDisplacement_inverse_continuous hk F hF hl
  · intro q x
    change P.realization x + F q (P.realization x) = _
    have he : F q (P.realization x) = (P.withPoints q.val).realization x-P.realization x := by
      unfold F
      simp only [hW']
      change (∑ i : I, ((P.withPoints (vertexBasis i)).realization x 0) • ((q.val-P.point) i)) = _
      rw [← P.realization_vertex_weights (q.val-P.point) x]
      refine Quotient.inductionOn x (fun y => ?_)
      exact (P.edgeEval_displacement q.val y).symm
    rw [he]
    abel

end
end KnotRemanence
