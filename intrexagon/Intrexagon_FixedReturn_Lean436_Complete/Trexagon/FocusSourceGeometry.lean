import TrexagonCompat
import MovingFocusSourcePieces
import Trefoil.FiberFrame
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

noncomputable section

private theorem binormal_eval (v w x : Space) : binormalForm v w x =
    (v 1*w 2-v 2*w 1)*x 0 + (v 2*w 0-v 0*w 2)*x 1 +
      (v 0*w 1-v 1*w 0)*x 2 := rfl

private theorem binormal_self_left (v w : Space) : binormalForm v w v=0 := by
  rw [binormal_eval]
  ring

private theorem binormal_self_right (v w : Space) : binormalForm v w w=0 := by
  rw [binormal_eval]
  ring

private theorem binormal_cyclic (v w j : Space) :
    binormalForm w j v=binormalForm v w j := by
  simp only [binormal_eval]
  ring

theorem source_derivative_basis_independent (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) :
    LinearIndependent ℝ ![deriv K.curve focus,
      deriv (deriv K.curve) focus,deriv (deriv (deriv K.curve)) focus] := by
  let v := deriv K.curve focus
  let w := deriv (deriv K.curve) focus
  let j := deriv (deriv (deriv K.curve)) focus
  have nonzero : binormalForm v w j≠0 := nz
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  simp only [Fin.sum_univ_three] at eq
  change c 0 • v+c 1 • w+c 2 • j=0 at eq
  have a := congrArg (binormalForm w j) eq
  have b := congrArg (binormalForm j v) eq
  have d := congrArg (binormalForm v w) eq
  simp only [map_add,map_smul,smul_eq_mul,map_zero,
    binormal_self_left,binormal_self_right,mul_zero,zero_add,add_zero] at a b d
  have a0 : c 0=0 := (mul_eq_zero.mp a).resolve_right
    (by simpa only [binormal_cyclic] using! nonzero)
  have a1 : c 1=0 := (mul_eq_zero.mp b).resolve_right
    (by simpa only [binormal_cyclic j v w,binormal_cyclic w j v] using! nonzero)
  have a2 : c 2=0 := (mul_eq_zero.mp d).resolve_right nonzero
  fin_cases i <;> assumption

noncomputable def sourceJetBasis (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) : Module.Basis (Fin 3) ℝ Space :=
  basisOfLinearIndependentOfCardEqFinrank (source_derivative_basis_independent K focus nz)
    (by simp [finrank_euclideanSpace_fin])

theorem sourceJetBasis_vectors (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) :
    (sourceJetBasis K focus nz : Fin 3 → Space)=
      ![deriv K.curve focus,deriv (deriv K.curve) focus,
        deriv (deriv (deriv K.curve)) focus] :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

noncomputable def sourceJetMap (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) : Space ≃L[ℝ] (Fin 3 → ℝ) :=
  (sourceJetBasis K focus nz).equivFun.toContinuousLinearEquiv

noncomputable def sourceObservation (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (i : Fin 3) : Space →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((sourceJetBasis K focus nz).coord i)

theorem sourceObservation_eq (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (i : Fin 3) (x : Space) :
    sourceObservation K focus nz i x=sourceJetMap K focus nz x i := rfl

theorem sourceObservation_basis (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (i j : Fin 3) :
    sourceObservation K focus nz i (sourceJetBasis K focus nz j)=
      if j=i then 1 else 0 := by
  simp [sourceObservation,Module.Basis.coord_apply,Finsupp.single_apply]

theorem sourceObservation_binormal (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (x : Space) :
    torsionNumerator K focus * sourceObservation K focus nz 2 x =
      binormalForm (deriv K.curve focus) (deriv (deriv K.curve) focus) x := by
  let B := sourceJetBasis K focus nz
  let N := binormalForm (deriv K.curve focus) (deriv (deriv K.curve) focus)
  have rep := congrArg N (B.sum_repr x)
  rw [map_sum,Fin.sum_univ_three] at rep
  simp only [map_smul,smul_eq_mul] at rep
  have bv := sourceJetBasis_vectors K focus nz
  change (sourceJetBasis K focus nz : Fin 3 → Space)=_ at bv
  change B.repr x 0 * N (B 0)+B.repr x 1 * N (B 1)+B.repr x 2 * N (B 2)=N x at rep
  have b0 : N (B 0)=0 := by
    rw [show B 0=_ from congrFun bv 0]
    exact binormal_self_left (deriv K.curve focus) (deriv (deriv K.curve) focus)
  have b1 : N (B 1)=0 := by
    rw [show B 1=_ from congrFun bv 1]
    exact binormal_self_right (deriv K.curve focus) (deriv (deriv K.curve) focus)
  have b2 : N (B 2)=torsionNumerator K focus := by rw [show B 2=_ from congrFun bv 2]; rfl
  rw [b0,b1,b2,mul_zero,mul_zero,zero_add,zero_add] at rep
  change torsionNumerator K focus * B.repr x 2=N x
  simpa only [mul_comm] using! rep

noncomputable def sourceCoordinate (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (i : Fin 3) : ℝ → ℝ :=
  focalHeight K focus (sourceObservation K focus nz i)

theorem sourceCoordinate_analytic (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (i : Fin 3) (s : ℝ) :
    AnalyticAt ℝ (sourceCoordinate K focus nz i) s :=
  focalHeight_analytic K focus _ s

@[simp] theorem sourceCoordinate_zero (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (i : Fin 3) :
    sourceCoordinate K focus nz i 0=0 := by
  simp [sourceCoordinate,focalHeight]

theorem sourceCoordinate_derivatives (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (i : Fin 3) :
    deriv (sourceCoordinate K focus nz i) 0=(if i=0 then 1 else 0) ∧
      deriv (deriv (sourceCoordinate K focus nz i)) 0=(if i=1 then 1 else 0) ∧
      deriv (deriv (deriv (sourceCoordinate K focus nz i))) 0=(if i=2 then 1 else 0) := by
  let N := sourceObservation K focus nz i
  let v := deriv K.curve
  let w := deriv v
  let j := deriv w
  have shift (f : ℝ → Space) (s : ℝ) (df : DifferentiableAt ℝ f (focus+s)) :
      HasDerivAt (fun t => f (focus+t)) (deriv f (focus+s)) s := by
    simpa only [Function.comp_def,one_smul] using!
      df.hasDerivAt.scomp s ((hasDerivAt_id s).const_add focus)
  have d1 : deriv (sourceCoordinate K focus nz i)=fun s => N (v (focus+s)) := by
    funext s
    have d := (shift K.curve s (K.analytic (focus+s) trivial).differentiableAt).sub_const (K.curve focus)
    simpa [sourceCoordinate,focalHeight,v] using!
      (N.hasFDerivAt.comp_hasDerivAt s d).deriv
  have d2 : deriv (deriv (sourceCoordinate K focus nz i))=fun s => N (w (focus+s)) := by
    rw [d1]
    funext s
    exact (N.hasFDerivAt.comp_hasDerivAt s
      (shift v s (K.analytic (focus+s) trivial).deriv.differentiableAt)).deriv
  have d3 : deriv (deriv (deriv (sourceCoordinate K focus nz i)))=fun s => N (j (focus+s)) := by
    rw [d2]
    funext s
    exact (N.hasFDerivAt.comp_hasDerivAt s
      (shift w s (K.analytic (focus+s) trivial).deriv.deriv.differentiableAt)).deriv
  have basisValue (k : Fin 3) := sourceObservation_basis K focus nz i k
  rw [sourceJetBasis_vectors] at basisValue
  rw [d3,d2,d1]
  simp only [add_zero]
  exact ⟨by simpa [N,v,eq_comm] using! basisValue 0,
    by simpa [N,w,v,eq_comm] using! basisValue 1,
    by simpa [N,j,w,v,eq_comm] using! basisValue 2⟩

theorem sourceCoordinate_orders (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) :
    (sourceCoordinate_analytic K focus nz 0 0).order=1 ∧
      (sourceCoordinate_analytic K focus nz 1 0).order=2 ∧
      (sourceCoordinate_analytic K focus nz 2 0).order=3 := by
  have d0 := sourceCoordinate_derivatives K focus nz 0
  have d1 := sourceCoordinate_derivatives K focus nz 1
  have d2 := sourceCoordinate_derivatives K focus nz 2
  norm_num at d0 d1 d2
  constructor
  · apply order_of_first_derivative_term (sourceCoordinate_analytic K focus nz 0 0) (n:=1)
    · intro j hj
      interval_cases j
      simp
    · simp [iteratedDeriv_succ,iteratedDeriv_zero,d0.1]
  constructor
  · apply order_of_first_derivative_term (sourceCoordinate_analytic K focus nz 1 0) (n:=2)
    · intro j hj
      interval_cases j
      · simp
      · simpa [iteratedDeriv_succ,iteratedDeriv_zero] using! d1.1
    · simp [iteratedDeriv_succ,iteratedDeriv_zero,d1.2.1]
  · apply order_of_first_derivative_term (sourceCoordinate_analytic K focus nz 2 0) (n:=3)
    · intro j hj
      interval_cases j
      · simp
      · simpa [iteratedDeriv_succ,iteratedDeriv_zero] using! d2.1
      · simpa [iteratedDeriv_succ,iteratedDeriv_zero] using! d2.2.1
    · simp [iteratedDeriv_succ,iteratedDeriv_zero,d2.2.2]

noncomputable def heightCoordinateEquiv (R : ℝ) (rn : R≠0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] HeightSpace where
  toFun v := (v 2,⟨v 0/R,v 1/R⟩)
  invFun p := ![R*p.2.re,R*p.2.im,p.1]
  left_inv v := by
    funext i
    fin_cases i <;> simp <;> field_simp [rn]
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> simp [rn]
  map_add' v w := by
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> simp [add_div]
  map_smul' c v := by
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> simp [mul_div_assoc]

noncomputable def sourceAffineCoordinates (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    Space ≃ᵃ[ℝ] HeightSpace :=
  ((AffineEquiv.vaddConst ℝ (K.curve focus)).symm.trans
    (sourceJetMap K focus nz).toLinearEquiv.toAffineEquiv).trans
      (heightCoordinateEquiv R rn).toAffineEquiv

theorem sourceAffineCoordinates_apply (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) (x : Space) :
    sourceAffineCoordinates K focus nz R rn x =
      (sourceObservation K focus nz 2 (x-K.curve focus),
       (⟨sourceObservation K focus nz 0 (x-K.curve focus)/R,
         sourceObservation K focus nz 1 (x-K.curve focus)/R⟩ : ℂ)) := rfl

@[simp] theorem sourceAffineCoordinates_focus (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    sourceAffineCoordinates K focus nz R rn (K.curve focus)=0 := by
  rw [sourceAffineCoordinates_apply]
  simp
  rfl

theorem sourceAffineCoordinates_source (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) (s : ℝ) :
    sourceAffineCoordinates K focus nz R rn (K.curve (focus+s)) =
      (sourceCoordinate K focus nz 2 s,
       (⟨sourceCoordinate K focus nz 0 s/R,sourceCoordinate K focus nz 1 s/R⟩ : ℂ)) := rfl

theorem sourceAffineCoordinates_edge (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0)
    (A B : Space) (k : ℝ) :
    sourceAffineCoordinates K focus nz R rn (edge A B k) =
      (1-k) • sourceAffineCoordinates K focus nz R rn A +
        k • sourceAffineCoordinates K focus nz R rn B := by
  simpa only [edge,AffineMap.lineMap_apply_module] using!
    (sourceAffineCoordinates K focus nz R rn).apply_lineMap A B k

noncomputable def sourceHeightChart (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    HeightSpace ≃ₜ Space :=
  (sourceAffineCoordinates K focus nz R rn).symm.toHomeomorphOfFiniteDimensional

theorem sourceHeightChart_source (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) (s : ℝ) :
    sourceHeightChart K focus nz R rn
      (sourceCoordinate K focus nz 2 s,
       (⟨sourceCoordinate K focus nz 0 s/R,sourceCoordinate K focus nz 1 s/R⟩ : ℂ)) =
      K.curve (focus+s) := by
  rw [←sourceAffineCoordinates_source K focus nz R rn s]
  exact (sourceAffineCoordinates K focus nz R rn).symm_apply_apply _

theorem source_longitudinal_inverse (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) :
    ∃ r > (0:ℝ),
      StrictMonoOn (sourceCoordinate K focus nz 0) (Icc (-r) r) ∧
      ∃ G : Icc (-r) r ≃ₜ
          Icc (sourceCoordinate K focus nz 0 (-r)) (sourceCoordinate K focus nz 0 r),
        ∀ s, (G s:ℝ)=sourceCoordinate K focus nz 0 s := by
  let x := sourceCoordinate K focus nz 0
  have d0 : deriv x 0=1 := by
    simpa [x] using! (sourceCoordinate_derivatives K focus nz 0).1
  have pos : ∀ᶠ s in 𝓝 (0:ℝ), 0<deriv x s :=
    (sourceCoordinate_analytic K focus nz 0 0).deriv.continuousAt.tendsto.eventually_const_lt
      (by rw [d0]; norm_num)
  obtain ⟨R,rp,win⟩ := Metric.eventually_nhds_iff.mp pos
  let r := R/2
  have rpos : 0<r := half_pos rp
  have good (s : ℝ) (hs : s∈Icc (-r) r) : 0<deriv x s := by
    apply win
    rw [Real.dist_eq,sub_zero,abs_lt]
    dsimp [r] at hs
    constructor <;> linarith [hs.1,hs.2]
  have cont : ContinuousOn x (Icc (-r) r) := fun s _ =>
    (sourceCoordinate_analytic K focus nz 0 s).continuousAt.continuousWithinAt
  have mono : StrictMonoOn x (Icc (-r) r) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) cont
      (fun s hs => good s (by rw [interior_Icc] at hs; exact Ioo_subset_Icc_self hs))
  have lr : -r≤r := by linarith
  have lo := left_mem_Icc.mpr lr
  have hi := right_mem_Icc.mpr lr
  let f (s : Icc (-r) r) : Icc (x (-r)) (x r) :=
    ⟨x s,mono.monotoneOn lo s.property s.property.1,
      mono.monotoneOn s.property hi s.property.2⟩
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc lr cont y.property
    exact ⟨⟨s,hs⟩,Subtype.ext eq⟩
  let E := Equiv.ofBijective f ⟨fun a b eq =>
    Subtype.ext (mono.injOn a.property b.property (congrArg Subtype.val eq)),sur⟩
  have ce : Continuous E := cont.restrict.subtype_mk _
  exact ⟨r,rpos,mono,ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

end
end Trefoil.MovingFocus
