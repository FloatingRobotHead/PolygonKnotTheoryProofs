import TrexagonCompat
import FocusSourceTransverseCut

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology
open private linear_shifted_source_derivatives from FocusSourceGeometryScreen
noncomputable section
set_option maxHeartbeats 600000

noncomputable def orientedSourceCutFrame (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus ≠ 0) (X : ℝ ≃L[ℝ] ℝ) : Space ≃L[ℝ] CutPoint :=
  (sourceCutFrame K focus nz).trans (X.prodCongr (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)))

theorem oriented_source_frame_transverse_cut_family (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {anchor outer ca cb ε : ℝ}
    (left : K.curve anchor=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve outer=K.curve focus+cb • deriv K.curve focus)
    (X : ℝ ≃L[ℝ] ℝ) (caNeg : X ca < 0) (cbPos : 0 < X cb)
    (outerLateral : sourceObservation K focus nz 1 (deriv K.curve outer)≠0)
    (outerTangent : sourceObservation K focus nz 2 (deriv K.curve outer)=0)
    (outerCurvature : sourceObservation K focus nz 2 (deriv (deriv K.curve) outer)≠0)
    (ep : 0<ε) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ τ w : C(RegularizationStrength,ℝ),
        Continuous (fun δ => K.curve (outer+τ δ)) ∧
        ∀ δ : RegularizationStrength,
          |τ δ|<ε ∧ (k δ:ℝ)∈Ioo (0:ℝ) 1 ∧ w δ∈Ioo (0:ℝ) 1 ∧
          edge (regularizedOriginalPoint K (orientedSourceCutFrame K focus nz X) focus (-h) δ)
            (regularizedOriginalPoint K (orientedSourceCutFrame K focus nz X) focus h δ) (k δ)=
            edge (K.curve anchor) (K.curve (outer+τ δ)) (w δ) ∧
          |sourceObservation K focus nz 2 (K.curve (outer+τ δ)-K.curve focus)|≤B*h^4 ∧
          LinearIndependent ℝ ![deriv K.curve (outer+τ δ),
            regularizedOriginalPoint K (orientedSourceCutFrame K focus nz X) focus h δ-
              regularizedOriginalPoint K (orientedSourceCutFrame K focus nz X) focus (-h) δ,
            K.curve (outer+τ δ)-K.curve anchor] := by
  let F := orientedSourceCutFrame K focus nz X
  have fx : originalScreenX K F anchor focus=fun s => X (sourceCoordinate K focus nz 0 s-ca) := by
    funext s
    exact congrArg (fun p : CutPoint => X p.1) (sourceCutFrame_anchored_source K focus nz left s)
  have fy : originalScreenY K F anchor focus=sourceCoordinate K focus nz 1 := by
    funext s
    exact congrArg (fun p : CutPoint => p.2.1) (sourceCutFrame_anchored_source K focus nz left s)
  have fz : originalScreenZ K F anchor focus=sourceCoordinate K focus nz 2 := by
    funext s
    exact congrArg (fun p : CutPoint => p.2.2) (sourceCutFrame_anchored_source K focus nz left s)
  have coord := sourceCutFrame_outer_coordinates K focus nz left right
  have ox : originalScreenX K F anchor outer 0=X (cb-ca) := congrArg (fun p : CutPoint => X p.1) coord
  have oy : originalScreenY K F anchor outer 0=0 := congrArg (fun p : CutPoint => p.2.1) coord
  have oz : originalScreenZ K F anchor outer 0=0 := congrArg (fun p : CutPoint => p.2.2) coord
  have positive : 0<originalScreenX K F anchor focus 0 := by
    rw [fx]
    change 0<X (sourceCoordinate K focus nz 0 0-ca)
    rw [sourceCoordinate_zero,zero_sub,map_neg]
    linarith
  have ahead : originalScreenX K F anchor focus 0<originalScreenX K F anchor outer 0 := by
    rw [fx,ox]
    change X (sourceCoordinate K focus nz 0 0-ca)<X (cb-ca)
    rw [sourceCoordinate_zero,zero_sub,map_neg,map_sub]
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
      add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right] using! eq
  obtain ⟨B,Bp,r,rp,family⟩ := original_symmetric_cut_family_transverse K F anchor focus outer positive ahead
    focalOrder (by norm_num : (0:ℝ)<1/6) focalLimit oy transverse outerOrder ep
  refine ⟨B,Bp,r,rp,?_⟩
  intro h hh
  obtain ⟨k,τ,w,cont,all⟩ := family h hh
  refine ⟨k,τ,w,cont,?_⟩
  intro δ
  obtain ⟨small,ki,wi,hit,bound,ind⟩ := all δ
  exact ⟨small,ki,wi,hit,(by rwa [actualHeight] at bound),ind⟩

theorem source_frame_transverse_cut_family (K : AnalyticKnot) (focus : ℝ)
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
          |sourceObservation K focus nz 2 (K.curve (outer+τ δ)-K.curve focus)|≤B*h^4 ∧
          LinearIndependent ℝ ![deriv K.curve (outer+τ δ),
            regularizedOriginalPoint K (sourceCutFrame K focus nz) focus h δ-
              regularizedOriginalPoint K (sourceCutFrame K focus nz) focus (-h) δ,
            K.curve (outer+τ δ)-K.curve anchor] := by
  exact oriented_source_frame_transverse_cut_family K focus nz left right
    (ContinuousLinearEquiv.refl ℝ ℝ) caNeg cbPos outerLateral outerTangent outerCurvature ep

end
end Trefoil.MovingFocus
