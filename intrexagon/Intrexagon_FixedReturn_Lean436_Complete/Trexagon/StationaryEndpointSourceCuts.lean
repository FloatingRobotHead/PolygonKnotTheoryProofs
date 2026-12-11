import TrexagonCompat
import StationaryApexTransverse

namespace Trefoil.Cone
open Set Filter
open scoped Topology
open private Trefoil.OneHole.Extraction.independent_three from GoodPlaneExtraction
noncomputable section

private theorem lateral_signed_scale {K : AnalyticKnot} {c q : ℝ}
    (G : LateralHit K c q 1) (s : ℝ) :
    ScaledEndpoint (fun e => K.curve (c+e*s)) q (s*G.velocity 0)
      ((s*G.velocity 0)^2/(1-q)) := by
  have H := (MarkSample.lateral G (s*G.velocity 0)).scaled_endpoint
  change ScaledEndpoint (fun e => K.curve (c+e^1*((s*G.velocity 0)/G.velocity 0)))
    q (s*G.velocity 0) ((s*G.velocity 0)^2/(1-q)) at H
  simpa [G.transverse] using! H

theorem crossed_source_from_plane {K : AnalyticKnot} {a l r d e : ℝ} (ep : 0 < e)
    (anchor : K.curve a = 0) (C : Space) (cne : C 2 ≠ 0)
    (leftPlane : scaledPlane e C (K.curve l) = 0)
    (rightPlane : scaledPlane e C (K.curve r) = 0)
    (endPlane : scaledPlane e C (K.curve d) = 0)
    (tv : scaledPlane e C (deriv K.curve d) ≠ 0)
    (bounds : let L := scalePoint e (K.curve l)
              let R := scalePoint e (K.curve r)
              let D := scalePoint e (K.curve d)
              xyDet L R D ≠ 0 ∧ xyActiveFraction L R D ∈ Ioo (0:ℝ) 1 ∧
                xyReturnFraction L R D ∈ Ioo (0:ℝ) 1) :
    (∃ k ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
      edge (K.curve l) (K.curve r) k = edge (K.curve a) (K.curve d) w) ∧
    LinearIndependent ℝ ![deriv K.curve d,K.curve r-K.curve l,K.curve d-K.curve a] := by
  let L := scalePoint e (K.curve l)
  let R := scalePoint e (K.curve r)
  let D := scalePoint e (K.curve d)
  have planeL : planeForm C L=0 := by
    dsimp only [L]
    rw [scaledPlane_scalePoint ep.ne',leftPlane,zero_div]
  have planeR : planeForm C R=0 := by
    dsimp only [R]
    rw [scaledPlane_scalePoint ep.ne',rightPlane,zero_div]
  have planeD : planeForm C D=0 := by
    dsimp only [D]
    rw [scaledPlane_scalePoint ep.ne',endPlane,zero_div]
  have cross := edge_crossing_of_xy bounds.1 cne planeL planeR planeD
  constructor
  · refine ⟨xyActiveFraction L R D,bounds.2.1,
      xyReturnFraction L R D,bounds.2.2,?_⟩
    apply scalePoint_injective ep.ne'
    rw [scalePoint_edge,scalePoint_edge,anchor]
    rw [show scalePoint e 0=0 by ext j; fin_cases j <;> simp [scalePoint]]
    exact cross
  · let N : Space →L[ℝ] ℝ := planeForm !₂[e^2*C 0,e*C 1,C 2]
    have nv (X : Space) : N X=scaledPlane e C X := rfl
    have nl : N (K.curve l)=0 := leftPlane
    have nr : N (K.curve r)=0 := rightPlane
    have nd : N (K.curve d)=0 := endPlane
    have rawdet : xyDet (K.curve l) (K.curve r) (K.curve d)≠0 := by
      intro eq
      apply bounds.1
      rw [xyDet_scalePoint,eq,zero_div]
    rw [anchor,sub_zero]
    exact Trefoil.OneHole.Extraction.independent_three (nv _ ▸ tv)
      (by rw [map_sub,nr,nl,sub_self]) nd (independent_pair_of_xyDet rawdet)

theorem endpoint_crossed_source_samples {K : AnalyticKnot} {a c t q : ℝ}
    (anchor : K.curve a=0) (G : LateralHit K c q 1) (P : ApexHit K t 1)
    (hq : q∈Ioo (0:ℝ) 1) (ac : a<c) (ct : c<t) (span : t<a+1) :
    ∃ h : ℝ → ℝ,
      Tendsto h (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun e => h e/e^2) (𝓝[>] 0)
        (𝓝 (G.velocity 0^2/(q*(1-q)*P.vertical 0))) ∧
      ScaledEndpoint (fun e => K.curve (t+h e)) 1 0
        (G.velocity 0^2/(q*(1-q))) ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0,
        a<c-e ∧ c-e<c+e ∧ c+e<t+h e ∧ t+h e<a+1 ∧
        (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
          edge (K.curve (c-e)) (K.curve (c+e)) v=
            edge (K.curve a) (K.curve (t+h e)) w) ∧
        LinearIndependent ℝ ![deriv K.curve (t+h e),
          K.curve (c+e)-K.curve (c-e),K.curve (t+h e)-K.curve a] := by
  obtain ⟨h,ht,ratio,scaled,hit⟩ := endpoint_coplanar_source_samples G P hq
  let L (e : ℝ) := scalePoint e (K.curve (c-e))
  let R (e : ℝ) := scalePoint e (K.curve (c+e))
  let D (e : ℝ) := scalePoint e (K.curve (t+h e))
  let C := G.endpointPlaneCoefficients
  have ll : Tendsto L (𝓝[>] 0)
      (𝓝 !₂[q,-G.velocity 0,G.velocity 0^2/(1-q)]) := by
    simpa [L,neg_sq,sub_eq_add_neg] using! (lateral_signed_scale G (-1)).tendsto_scalePoint
  have rl : Tendsto R (𝓝[>] 0)
      (𝓝 !₂[q,G.velocity 0,G.velocity 0^2/(1-q)]) := by
    simpa [R] using! (lateral_signed_scale G 1).tendsto_scalePoint
  have dl : Tendsto D (𝓝[>] 0)
      (𝓝 !₂[1,0,(G.velocity 0^2/(1-q))/q]) := by
    simpa [D,div_div,mul_comm] using! scaled.tendsto_scalePoint
  have lim := (ll.prodMk_nhds rl).prodMk_nhds dl
  have inside := lim.eventually (endpoint_crossing_fractions hq G.transverse)
  have c0 : C 0 2=q*G.velocity 0 := by
    change G.endpointPlaneCoefficients 0 2=q*G.velocity 0
    rw [LateralHit.endpointPlaneCoefficients_zero]
    rfl
  have cn : C 0 2≠0 := c0 ▸ mul_ne_zero hq.1.ne' G.transverse
  have cc : ContinuousAt (fun e => C e 2) 0 :=
    ((EuclideanSpace.proj 2).continuous.continuousAt.comp G.endpointPlaneCoefficients_continuousAt)
  have cne : ∀ᶠ e : ℝ in 𝓝[>] 0, C e 2≠0 :=
    (cc.eventually_ne cn).filter_mono nhdsWithin_le_nhds
  have et : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ltime : Tendsto (fun e : ℝ => c-e) (𝓝[>] 0) (𝓝 c) := by
    simpa using! (tendsto_const_nhds (x:=c)).sub et
  have rtime : Tendsto (fun e : ℝ => c+e) (𝓝[>] 0) (𝓝 c) := by
    simpa using! (tendsto_const_nhds (x:=c)).add et
  have dtime : Tendsto (fun e => t+h e) (𝓝[>] 0) (𝓝 t) := by
    simpa using! (tendsto_const_nhds (x:=t)).add ht
  have transv := apex_transverse_to_scaled_planes P C
    G.endpointPlaneCoefficients_continuousAt cn ht
  refine ⟨h,ht,ratio,scaled,?_⟩
  filter_upwards [hit,inside,cne,self_mem_nhdsWithin,
    ltime.eventually_const_lt ac,rtime.eventually_lt dtime ct,dtime.eventually_lt_const span,transv]
    with e he bounds cne ep al rb short tv
  have ep : 0<e := ep
  exact ⟨al,by linarith,rb,short,
    crossed_source_from_plane ep anchor (C e) cne he.2.1 he.2.2.1 he.2.2.2 tv bounds⟩

end
end Trefoil.Cone
