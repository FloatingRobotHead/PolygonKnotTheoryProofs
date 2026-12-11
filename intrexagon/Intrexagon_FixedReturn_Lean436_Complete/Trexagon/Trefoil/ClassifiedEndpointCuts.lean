import TrexagonCompat
import Trefoil.ClassifiedInteriorCuts
import Trefoil.FocalEndpointPlane

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Cone FocusCases MovingFocus Chunk9
open scoped Topology
open private lateral_signed_scale from StationaryEndpointSourceCuts
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem cubic_endpoint_transverse_family {c q : ℝ}
    (anchor : K.curve a = 0) (A : LateralHit K c q 1) (P : FocalHit K t 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (ac : a < c) (ct : c < t) (span : t < a+1) :
    ∃ v : ℝ → ℝ, AnalyticAt ℝ v 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), TransverseSourceCut K a c (r^3) (t+r^2*v r) := by
  obtain ⟨v,av,nz,height,root⟩ := cubic_endpoint_plane_roots A P hq
  let F := 𝓝[>] (0:ℝ)
  let L (r : ℝ) := scalePoint (r^3) (K.curve (c-r^3))
  let R (r : ℝ) := scalePoint (r^3) (K.curve (c+r^3))
  let D (r : ℝ) := scalePoint (r^3) (K.curve (t+r^2*v r))
  let C := A.endpointPlaneCoefficients
  have rt : Tendsto id F (𝓝 0) := nhdsWithin_le_nhds
  have rt3 : Tendsto (fun r : ℝ => r^3) F (𝓝 0) := by simpa using! rt.pow 3
  have positive : ∀ᶠ r : ℝ in F, 0 < r^3 := (show ∀ᶠ r : ℝ in F, 0 < r from self_mem_nhdsWithin).mono (fun _ h => pow_pos h 3)
  have width : Tendsto (fun r : ℝ => r^3) F F := tendsto_nhdsWithin_iff.mpr ⟨rt3,positive⟩
  have vv := av.continuousAt.tendsto.mono_left (show F ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have time : Tendsto (fun r : ℝ => r^2*v r) F (𝓝 0) := by simpa using! (rt.pow 2).mul vv
  have dt : Tendsto (fun r => t+r^2*v r) F (𝓝 t) := by simpa using! (tendsto_const_nhds (x:=t)).add time
  have ll : Tendsto L F (𝓝 !₂[q,-A.velocity 0,A.velocity 0^2/(1-q)]) := by
    simpa [L,neg_sq,sub_eq_add_neg] using! (lateral_signed_scale A (-1)).tendsto_scalePoint.comp width
  have rr : Tendsto R F (𝓝 !₂[q,A.velocity 0,A.velocity 0^2/(1-q)]) := by
    simpa [R] using! (lateral_signed_scale A 1).tendsto_scalePoint.comp width
  have dd : Tendsto D F (𝓝 !₂[1,0,(A.velocity 0^2/(1-q))/q]) := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · change Tendsto (fun r => K.curve (t+r^2*v r) 0) F (𝓝 1)
      rw [←P.level]
      exact (K.coordAt 0 t).continuousAt.tendsto.comp dt
    · change Tendsto (fun r => K.curve (t+r^2*v r) 1 / r^3) F (𝓝 0)
      have ly : Tendsto (fun r : ℝ => r*(v r)^2*P.lateral (r^2*v r)) F (𝓝 0) := by
        simpa using! (rt.mul (vv.pow 2)).mul (P.lat_cont.tendsto.comp time)
      apply Tendsto.congr' _ ly
      filter_upwards [time.eventually P.germ,self_mem_nhdsWithin] with r hit pos
      change r*(v r)^2*P.lateral (r^2*v r) = K.curve (t+r^2*v r) 1/r^3
      rw [hit.1]
      field_simp [show r ≠ 0 from (show 0 < r from pos).ne'] <;> ring
    · change Tendsto (fun r => K.curve (t+r^2*v r) 2 / (r^3)^2) F (𝓝 ((A.velocity 0^2/(1-q))/q))
      have lz := (vv.pow 3).mul (P.vert_cont.tendsto.comp time)
      rw [height,←div_div,div_right_comm] at lz
      apply Tendsto.congr' _ lz
      filter_upwards [time.eventually P.germ,self_mem_nhdsWithin] with r hit pos
      change (v r)^3*P.vertical (r^2*v r) = K.curve (t+r^2*v r) 2/(r^3)^2
      rw [hit.2]
      field_simp [show r ≠ 0 from (show 0 < r from pos).ne'] <;> ring
  have crossing := ((ll.prodMk_nhds rr).prodMk_nhds dd).eventually (endpoint_crossing_fractions hq A.transverse)
  have cne : C 0 2 ≠ 0 := by
    dsimp [C]
    rw [A.endpointPlaneCoefficients_zero]
    exact mul_ne_zero hq.1.ne' A.transverse
  have coeff := ((EuclideanSpace.proj 2).continuous.continuousAt.comp A.endpointPlaneCoefficients_continuousAt).eventually_ne cne
  have ltime : Tendsto (fun r : ℝ => c-r^3) F (𝓝 c) := by simpa using! (tendsto_const_nhds (x:=c)).sub rt3
  have rtime : Tendsto (fun r : ℝ => c+r^3) F (𝓝 c) := by simpa using! (tendsto_const_nhds (x:=c)).add rt3
  refine ⟨v,av,nz,?_⟩
  filter_upwards [crossing,root,rt3.eventually coeff,rt3.eventually A.endpointPlane_hits,positive,
    ltime.eventually_const_lt ac,rtime.eventually_lt dt ct,dt.eventually_lt_const span]
    with r bounds eq cn sides rp al rd short
  obtain ⟨⟨k,ki,w,wi,hit⟩,ind⟩ :=
    crossed_source_from_plane rp anchor (C (r^3)) cn sides.1 sides.2 eq.1 eq.2 bounds
  exact ⟨al,sub_lt_self _ rp,lt_add_of_pos_right _ rp,rd,short,k,ki,w,wi,hit,ind,
    private_cuts_accumulate (nonplanar_of_source_cut_transversality ind) al (by linarith) rd short ki wi hit ind⟩

theorem original_cut_of_affine (M : Space ≃ᵃ[ℝ] Space) {u h d : ℝ}
    (cut : TransverseSourceCut (affineKnot K M) a u h d) : TransverseSourceCut K a u h d := by
  obtain ⟨al,lu,ur,rd,span,k,ki,w,wi,eq,ind,_⟩ := cut
  have hit : edge (K.curve (u-h)) (K.curve (u+h)) k = edge (K.curve a) (K.curve d) w := by
    apply M.injective
    rw [←edge_affine_frame,←edge_affine_frame]
    exact eq
  have diff (s b : ℝ) : M.linear (K.curve s-K.curve b) = (affineKnot K M).curve s-(affineKnot K M).curve b := by
    change _ = M (K.curve s)-M (K.curve b)
    rw [map_sub,affine_formula M (K.curve s),affine_formula M (K.curve b)]
    abel
  let vectors := ![deriv K.curve d,K.curve (u+h)-K.curve (u-h),K.curve d-K.curve a]
  have image : M.linear.toLinearMap ∘ vectors = ![deriv (affineKnot K M).curve d,
      (affineKnot K M).curve (u+h)-(affineKnot K M).curve (u-h),(affineKnot K M).curve d-(affineKnot K M).curve a] := by
    funext j
    fin_cases j
    · exact (affineKnot_deriv K M d).symm
    · exact diff _ _
    · exact diff _ _
  have original : LinearIndependent ℝ vectors := LinearIndependent.of_comp M.linear.toLinearMap (image ▸ ind)
  exact ⟨al,lu,ur,rd,span,k,ki,w,wi,hit,original,
    private_cuts_accumulate (nonplanar_of_source_cut_transversality original) al (lu.trans ur) rd span ki wi hit original⟩

theorem classified_endpoint_transverse_cuts (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (terminal : G.u = t) (site : i ∈ physicalSites K a t) (span : t < a+1) :
    ∀ η > 0, ∃ r > 0, ∀ h ∈ Ioo (0:ℝ) r,
      ∃ d : ℝ, |d-t| < η ∧ TransverseSourceCut K a i h d := by
  obtain ⟨M⟩ := chord_focus_model D G
  obtain ⟨x,hx,hit⟩ := site.2
  have atOne : K.curve t = edge (K.curve a) (K.curve t) 1 := by simp [edge]
  have z1 : G.z = 1 := ((focus_coordinate_iff D G ⟨site.1.1.trans site.1.2,span⟩ atOne).mpr terminal.symm).symm
  have nonfocal : x ≠ G.z := z1 ▸ hx.2.ne
  obtain ⟨A⟩ := M.lateral i x hit nonfocal
  have anchor : (affineKnot K M.frame).curve a = 0 := by
    change M.frame (K.curve a) = 0
    calc _ = toSpace (0,0,0) := by simpa [edge] using! M.line 0
         _ = 0 := by ext j; fin_cases j <;> simp [toSpace,Matrix.cons_val_two]
  have A' : LateralHit (affineKnot K M.frame) i x 1 := z1 ▸ A
  have P : FocalHit (affineKnot K M.frame) t 1 :=
    Eq.mp (congrArg₂ (FocalHit (affineKnot K M.frame)) terminal z1) M.focus
  obtain ⟨v,av,_,regular⟩ := cubic_endpoint_transverse_family anchor A' P hx site.1.1 site.1.2 span
  intro η hp
  have time : Tendsto (fun r : ℝ => r^2*v r) (𝓝[>] 0) (𝓝 0) := by
    have limit : Tendsto (fun r : ℝ => r^2*v r) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuousAt_id.pow 2).mul av.continuousAt).tendsto
    exact limit.mono_left nhdsWithin_le_nhds
  have small := time.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hp) hp)
  obtain ⟨ρ,rp,all⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp (regular.and small)
  refine ⟨ρ^3,pow_pos rp 3,?_⟩
  intro h hh
  let r := cubeRoot h
  have r3 : r^3 = h := cubeRoot_cube _
  have strict : StrictMono (fun x : ℝ => x^3) := (by decide : Odd 3).strictMono_pow
  have pos : 0 < r := strict.lt_iff_lt.mp (by simpa only [zero_pow (by decide : 3≠0),r3] using! hh.1)
  have less : r < ρ := strict.lt_iff_lt.mp (by simpa only [r3] using! hh.2)
  obtain ⟨cut,close⟩ := all (show r ∈ Ioo (0:ℝ) ρ from ⟨pos,less⟩)
  refine ⟨t+r^2*v r,by simpa only [add_sub_cancel_left,abs_lt] using! close,?_⟩
  rw [←r3]
  exact original_cut_of_affine M.frame cut

theorem classified_moving_source_cuts (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (selected : Selected K a t i) (noHex : ¬HasTrefoilHexagon K) :
    ∃ u ∈ physicalSites K a t,
      (G.u = t ∧ u=i ∨ G.u ∈ Ioo a t ∧ u=G.u) ∧
      ∀ η > 0, ∃ r > 0, ∀ h ∈ Ioo (0:ℝ) r,
        ∃ d : ℝ, |d-t| < η ∧ TransverseSourceCut K a u h d := by
  obtain ⟨M,order⟩ := classified_focus_order D G selected noHex
  have span := selected.loss.in_source_turn.2
  rcases order.2.2 with ⟨terminal,_⟩ | ⟨site,longitude,_⟩
  · exact ⟨i,selected.active,.inl ⟨terminal,rfl⟩,classified_endpoint_transverse_cuts D G terminal selected.active span⟩
  · exact ⟨G.u,site,.inr ⟨site.1,rfl⟩,classified_interior_transverse_cuts D G site.1 longitude span⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
