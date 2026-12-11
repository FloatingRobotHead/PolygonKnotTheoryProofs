import TrexagonCompat
import StationaryApexPlane

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

noncomputable def LateralHit.endpointPlaneCoefficients {K : AnalyticKnot} {c q : ℝ}
    (G : LateralHit K c q 1) (e : ℝ) : Space :=
  !₂[-(G.velocity (-e)*G.height e+G.height (-e)*G.velocity e)/2,
    (G.height (-e)*K.curve (c+e) 0-K.curve (c-e) 0*G.height e)/2,
    (K.curve (c-e) 0*G.velocity e+G.velocity (-e)*K.curve (c+e) 0)/2]

theorem LateralHit.endpointPlaneCoefficients_continuousAt
    {K : AnalyticKnot} {c q : ℝ} (G : LateralHit K c q 1) :
    ContinuousAt G.endpointPlaneCoefficients 0 := by
  have vm : ContinuousAt (fun e => G.velocity (-e)) 0 :=
    G.vel_cont.comp_of_eq continuousAt_neg (neg_zero)
  have hm : ContinuousAt (fun e => G.height (-e)) 0 :=
    G.ht_cont.comp_of_eq continuousAt_neg (neg_zero)
  have xp : ContinuousAt (fun e => K.curve (c+e) 0) 0 :=
    (K.coordAt 0 c).continuousAt.comp_of_eq
      (continuousAt_const.add continuousAt_id) (add_zero _)
  have xm : ContinuousAt (fun e => K.curve (c-e) 0) 0 :=
    (K.coordAt 0 c).continuousAt.comp_of_eq
      (continuousAt_const.sub continuousAt_id) (sub_zero _)
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).continuousAt.comp
  apply continuousAt_pi.mpr
  intro j
  fin_cases j
  · exact ((vm.mul G.ht_cont).add (hm.mul G.vel_cont)).neg.div_const 2
  · exact ((hm.mul xp).sub (xm.mul G.ht_cont)).div_const 2
  · exact ((xm.mul G.vel_cont).add (vm.mul xp)).div_const 2

theorem LateralHit.endpointPlaneCoefficients_zero
    {K : AnalyticKnot} {c q : ℝ} (G : LateralHit K c q 1) :
    G.endpointPlaneCoefficients 0 =
      !₂[-G.velocity 0*G.height 0,0,q*G.velocity 0] := by
  ext j
  fin_cases j <;> simp [LateralHit.endpointPlaneCoefficients,G.level] <;> ring

theorem LateralHit.endpointPlane_hits
    {K : AnalyticKnot} {c q : ℝ} (G : LateralHit K c q 1) :
    ∀ᶠ e : ℝ in 𝓝 0,
      scaledPlane e (G.endpointPlaneCoefficients e) (K.curve (c-e))=0 ∧
      scaledPlane e (G.endpointPlaneCoefficients e) (K.curve (c+e))=0 := by
  have neg : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using! continuous_neg.tendsto (0:ℝ)
  have minus := neg.eventually G.germ
  filter_upwards [G.germ,minus] with e hp hm
  simp only [Function.comp_apply,sub_eq_add_neg] at hm ⊢
  constructor <;>
    simp [scaledPlane,LateralHit.endpointPlaneCoefficients,
      sub_eq_add_neg,hp.1,hp.2,hm.1,hm.2] <;> ring

theorem endpoint_coplanar_source_samples {K : AnalyticKnot} {c t q : ℝ}
    (G : LateralHit K c q 1) (P : ApexHit K t 1)
    (hq : q∈Ioo (0:ℝ) 1) :
    ∃ h : ℝ → ℝ,
      Tendsto h (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun e => h e/e^2) (𝓝[>] 0)
        (𝓝 (G.velocity 0^2/(q*(1-q)*P.vertical 0))) ∧
      ScaledEndpoint (fun e => K.curve (t+h e)) 1 0
        (G.velocity 0^2/(q*(1-q))) ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0,
        |h e|≤e ∧
        scaledPlane e (G.endpointPlaneCoefficients e) (K.curve (c-e))=0 ∧
        scaledPlane e (G.endpointPlaneCoefficients e) (K.curve (c+e))=0 ∧
        scaledPlane e (G.endpointPlaneCoefficients e) (K.curve (t+h e))=0 := by
  have Cz : G.endpointPlaneCoefficients 0 2=q*G.velocity 0 := by
    rw [G.endpointPlaneCoefficients_zero]
    rfl
  have Cx : G.endpointPlaneCoefficients 0 0= -G.velocity 0*G.height 0 := by
    rw [G.endpointPlaneCoefficients_zero]
    rfl
  obtain ⟨h,ht,ratio,scaled,hit⟩ := apex_hits_scaled_planes P G.endpointPlaneCoefficients
    G.endpointPlaneCoefficients_continuousAt (Cz ▸ mul_ne_zero hq.1.ne' G.transverse)
  have rvalue : -G.endpointPlaneCoefficients 0 0 /
      (G.endpointPlaneCoefficients 0 2*P.vertical 0)=
      G.velocity 0^2/(q*(1-q)*P.vertical 0) := by
    rw [Cx,Cz,G.quadratic]
    field_simp [G.transverse,hq.1.ne',sub_ne_zero.mpr hq.2.ne',P.exits] <;> ring
  have zvalue : -G.endpointPlaneCoefficients 0 0/G.endpointPlaneCoefficients 0 2=
      G.velocity 0^2/(q*(1-q)) := by
    rw [Cx,Cz,G.quadratic]
    field_simp [G.transverse,hq.1.ne',sub_ne_zero.mpr hq.2.ne'] <;> ring
  rw [rvalue] at ratio
  rw [zvalue] at scaled
  refine ⟨h,ht,ratio,scaled,?_⟩
  filter_upwards [hit,G.endpointPlane_hits.filter_mono nhdsWithin_le_nhds] with e he ge
  exact ⟨he.1,ge.1,ge.2,he.2⟩

end
end Trefoil.Cone
