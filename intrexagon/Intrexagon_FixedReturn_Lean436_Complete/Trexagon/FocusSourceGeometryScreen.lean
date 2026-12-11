import TrexagonCompat
import FocusSourceGeometry
import FocusOriginalCutFamily

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 600000

private theorem positive_cubic_coefficient {f : ℝ → ℝ} (af : AnalyticAt ℝ f 0)
    (ord : af.order=3) (third : deriv (deriv (deriv f)) 0=1) :
    Tendsto (fun s => f s/s^3) (𝓝[≠] 0) (𝓝 (1/6:ℝ)) := by
  obtain ⟨g,ag,_,rep⟩ := af.order_eq_nat_iff.mp ord
  have agree : f=ᶠ[𝓝 (0:ℝ)] fun s => s^3*g s := by
    simpa only [sub_zero,smul_eq_mul] using! rep
  have d1 : deriv f=ᶠ[𝓝 (0:ℝ)] fun s => 3*s^2*g s+s^3*deriv g s := by
    filter_upwards [ag.eventually_analyticAt,agree.eventuallyEq_nhds] with s gs eq
    rw [eq.deriv_eq]
    exact ((hasDerivAt_pow 3 s).mul gs.differentiableAt.hasDerivAt).deriv
  have d2 : deriv (deriv f)=ᶠ[𝓝 (0:ℝ)] fun s =>
      6*s*g s+6*s^2*deriv g s+s^3*deriv (deriv g) s := by
    filter_upwards [ag.eventually_analyticAt,d1.eventuallyEq_nhds] with s gs eq
    rw [eq.deriv_eq]
    have df := ((((hasDerivAt_pow 2 s).const_mul 3).mul gs.differentiableAt.hasDerivAt).add
      ((hasDerivAt_pow 3 s).mul gs.deriv.differentiableAt.hasDerivAt)).deriv
    convert! df using 1
    ring
  have d3 : HasDerivAt (fun s : ℝ =>
      6*s*g s+6*s^2*deriv g s+s^3*deriv (deriv g) s) (6*g 0) 0 := by
    have df := ((((hasDerivAt_id (0:ℝ)).const_mul 6).mul ag.differentiableAt.hasDerivAt).add
      (((hasDerivAt_pow 2 (0:ℝ)).const_mul 6).mul ag.deriv.differentiableAt.hasDerivAt)).add
        ((hasDerivAt_pow 3 (0:ℝ)).mul ag.deriv.deriv.differentiableAt.hasDerivAt)
    simpa only [Pi.add_def,Pi.mul_def,Nat.cast_ofNat,id_eq,pow_zero,pow_succ,zero_mul,mul_zero,mul_one,
      one_mul,zero_add,add_zero] using! df
  have coefficient : g 0=(1/6:ℝ) := by
    have equality : 6*g 0=1 := by
      rw [←d3.deriv,←d2.deriv_eq]
      exact third
    linarith
  have ratio : Tendsto (fun s => f s/s^3) (𝓝[≠] 0) (𝓝 (g 0)) := by
    apply (ag.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [nhdsWithin_le_nhds agree,self_mem_nhdsWithin] with s eq sn
    change s≠0 at sn
    rw [eq]
    field_simp
  simpa only [coefficient] using! ratio

theorem sourceCoordinate_cubic_limit (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) :
    Tendsto (fun s => sourceCoordinate K focus nz 2 s/s^3)
      (𝓝[≠] 0) (𝓝 (1/6:ℝ)) := by
  apply positive_cubic_coefficient (sourceCoordinate_analytic K focus nz 2 0)
    (sourceCoordinate_orders K focus nz).2.2
  simpa using! (sourceCoordinate_derivatives K focus nz 2).2.2

noncomputable def cutCoordinateEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] CutPoint where
  toFun v := (v 0,v 1,v 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def sourceCutFrame (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) : Space ≃L[ℝ] CutPoint :=
  (sourceJetMap K focus nz).trans cutCoordinateEquiv.toContinuousLinearEquiv

theorem sourceCutFrame_apply (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (x : Space) :
    sourceCutFrame K focus nz x=
      (sourceObservation K focus nz 0 x,sourceObservation K focus nz 1 x,
        sourceObservation K focus nz 2 x) := rfl

theorem sourceCutFrame_tangent (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) :
    sourceCutFrame K focus nz (deriv K.curve focus)=(1,0,0) := by
  have basisZero : sourceJetBasis K focus nz 0=deriv K.curve focus :=
    congrFun (sourceJetBasis_vectors K focus nz) 0
  have observation (i : Fin 3) : sourceObservation K focus nz i (deriv K.curve focus)=
      if 0=i then 1 else 0 := by
    rw [←basisZero]
    exact sourceObservation_basis K focus nz i 0
  rw [sourceCutFrame_apply]
  simp only [observation]
  norm_num <;> decide

theorem sourceCutFrame_anchored_source (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {anchor ca : ℝ}
    (tangent : K.curve anchor=K.curve focus+ca • deriv K.curve focus) (s : ℝ) :
    originalScreen K (sourceCutFrame K focus nz) anchor focus s=
      (sourceCoordinate K focus nz 0 s-ca,sourceCoordinate K focus nz 1 s,
        sourceCoordinate K focus nz 2 s) := by
  have difference : K.curve (focus+s)-K.curve anchor=
      (K.curve (focus+s)-K.curve focus)-ca • deriv K.curve focus := by
    rw [tangent]
    abel
  rw [originalScreen,difference,map_sub,map_smul,sourceCutFrame_tangent,sourceCutFrame_apply]
  ext <;> simp [sourceCoordinate,focalHeight]

theorem sourceCutFrame_outer_coordinates (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {anchor outer ca cb : ℝ}
    (left : K.curve anchor=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve outer=K.curve focus+cb • deriv K.curve focus) :
    originalScreen K (sourceCutFrame K focus nz) anchor outer 0=(cb-ca,0,0) := by
  have difference : K.curve outer-K.curve anchor=(cb-ca) • deriv K.curve focus := by
    rw [left,right]
    module
  simp only [originalScreen,add_zero,difference,map_smul,sourceCutFrame_tangent]
  ext <;> simp

private theorem linear_shifted_source_derivatives (K : AnalyticKnot)
    (N : Space →L[ℝ] ℝ) (anchor base : ℝ) :
    deriv (fun s => N (K.curve (base+s)-K.curve anchor)) 0=N (deriv K.curve base) ∧
      deriv (deriv (fun s => N (K.curve (base+s)-K.curve anchor))) 0=
        N (deriv (deriv K.curve) base) := by
  have shift (f : ℝ → Space) (s : ℝ) (df : DifferentiableAt ℝ f (base+s)) :
      HasDerivAt (fun t => f (base+t)) (deriv f (base+s)) s := by
    simpa only [Function.comp_def,one_smul] using!
      df.hasDerivAt.scomp s ((hasDerivAt_id s).const_add base)
  have first : deriv (fun s => N (K.curve (base+s)-K.curve anchor))=
      fun s => N (deriv K.curve (base+s)) := by
    funext s
    exact (N.hasFDerivAt.comp_hasDerivAt s
      ((shift K.curve s (K.analytic (base+s) trivial).differentiableAt).sub_const _)).deriv
  constructor
  · simp only [first,add_zero]
  · rw [first]
    simpa only [add_zero] using! (N.hasFDerivAt.comp_hasDerivAt 0
      (shift (deriv K.curve) 0 (K.analytic (base+0) trivial).deriv.differentiableAt)).deriv

theorem source_frame_symmetric_cut_family (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {anchor outer ca cb ε : ℝ}
    (left : K.curve anchor=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve outer=K.curve focus+cb • deriv K.curve focus)
    (caNeg : ca<0) (cbPos : 0<cb)
    (outerLateral : sourceObservation K focus nz 1 (deriv K.curve outer)≠0)
    (outerTangent : sourceObservation K focus nz 2 (deriv K.curve outer)=0)
    (outerCurvature : sourceObservation K focus nz 2 (deriv (deriv K.curve) outer)≠0)
    (ep : 0<ε) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ τ w : C(RegularizationStrength,ℝ),
        Continuous (fun δ => K.curve (outer+τ δ)) ∧
        ∀ δ : RegularizationStrength,
          |τ δ|<ε ∧ (k δ:ℝ)∈Ioo (0:ℝ) 1 ∧ w δ∈Ioo (0:ℝ) 1 ∧
          edge (regularizedOriginalPoint K (sourceCutFrame K focus nz) focus (-h) δ)
            (regularizedOriginalPoint K (sourceCutFrame K focus nz) focus h δ) (k δ)=
            edge (K.curve anchor) (K.curve (outer+τ δ)) (w δ) ∧
          |sourceObservation K focus nz 2 (K.curve (outer+τ δ)-K.curve focus)|≤B*h^4 := by
  let F := sourceCutFrame K focus nz
  have fx : originalScreenX K F anchor focus=fun s => sourceCoordinate K focus nz 0 s-ca := by
    funext s
    exact congrArg Prod.fst (sourceCutFrame_anchored_source K focus nz left s)
  have fy : originalScreenY K F anchor focus=sourceCoordinate K focus nz 1 := by
    funext s
    exact congrArg (fun p : CutPoint => p.2.1) (sourceCutFrame_anchored_source K focus nz left s)
  have fz : originalScreenZ K F anchor focus=sourceCoordinate K focus nz 2 := by
    funext s
    exact congrArg (fun p : CutPoint => p.2.2) (sourceCutFrame_anchored_source K focus nz left s)
  have coord := sourceCutFrame_outer_coordinates K focus nz left right
  have ox : originalScreenX K F anchor outer 0=cb-ca := congrArg Prod.fst coord
  have oy : originalScreenY K F anchor outer 0=0 := congrArg (fun p : CutPoint => p.2.1) coord
  have oz : originalScreenZ K F anchor outer 0=0 := congrArg (fun p : CutPoint => p.2.2) coord
  have positive : 0<originalScreenX K F anchor focus 0 := by
    rw [fx]
    change 0<sourceCoordinate K focus nz 0 0-ca
    rw [sourceCoordinate_zero]
    linarith
  have ahead : originalScreenX K F anchor focus 0<originalScreenX K F anchor outer 0 := by
    rw [fx,ox]
    change sourceCoordinate K focus nz 0 0-ca<cb-ca
    rw [sourceCoordinate_zero]
    linarith
  have transverse : deriv (originalScreenY K F anchor outer) 0≠0 := by
    change deriv (fun s => sourceObservation K focus nz 1 (K.curve (outer+s)-K.curve anchor)) 0≠0
    rw [(linear_shifted_source_derivatives K (sourceObservation K focus nz 1) anchor outer).1]
    exact outerLateral
  have outerDerivatives := linear_shifted_source_derivatives K (sourceObservation K focus nz 2) anchor outer
  change deriv (originalScreenZ K F anchor outer) 0=sourceObservation K focus nz 2 (deriv K.curve outer) ∧
    deriv (deriv (originalScreenZ K F anchor outer)) 0=
      sourceObservation K focus nz 2 (deriv (deriv K.curve) outer) at outerDerivatives
  have outerOrder : (originalScreenZ_analytic K F anchor outer 0).order=2 := by
    apply order_of_first_derivative_term (originalScreenZ_analytic K F anchor outer 0) (n:=2)
    · intro j hj
      interval_cases j
      · exact oz
      · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,outerDerivatives.1] using! outerTangent
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,outerDerivatives.2] using! outerCurvature
  have focalOrder : (originalScreenY_analytic K F anchor focus 0).order=2 := by
    simpa only [fy] using! (sourceCoordinate_orders K focus nz).2.1
  have focalLimit : Tendsto (fun s => originalScreenZ K F anchor focus s/s^3)
      (𝓝[≠] 0) (𝓝 (1/6:ℝ)) := by
    simpa only [fz] using! sourceCoordinate_cubic_limit K focus nz
  have actualHeight (v : ℝ) : originalScreenZ K F anchor outer v=
      sourceObservation K focus nz 2 (K.curve (outer+v)-K.curve focus) := by
    have eq := congrArg (fun p : CutPoint => p.2.2)
      (sourceCutFrame_anchored_source K focus nz left (outer+v-focus))
    simpa only [originalScreen,originalScreenZ,sourceCoordinate,focalHeight,
      add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right] using eq
  obtain ⟨B,Bp,r,rp,family⟩ := original_symmetric_cut_family K F anchor focus outer positive ahead
    focalOrder (by norm_num : (0:ℝ)<1/6) focalLimit oy transverse outerOrder ep
  refine ⟨B,Bp,r,rp,?_⟩
  intro h hh
  obtain ⟨k,τ,w,cont,all⟩ := family h hh
  refine ⟨k,τ,w,cont,?_⟩
  intro δ
  obtain ⟨small,ki,wi,hit,bound⟩ := all δ
  exact ⟨small,ki,wi,hit,by rwa [actualHeight] at bound⟩

end
end Trefoil.MovingFocus
