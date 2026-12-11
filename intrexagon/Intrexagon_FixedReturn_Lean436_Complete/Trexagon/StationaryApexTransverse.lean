import TrexagonCompat
import StationaryProjectedCrossings
import GoodPlaneExtraction

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

theorem ApexHit.hasDerivAt_vertical {K : AnalyticKnot} {t p : ℝ}
    (P : ApexHit K t p) : HasDerivAt (fun s => K.curve s 2) (P.vertical 0) t := by
  have zero : K.curve t 2=0 := by simpa using! P.germ.self_of_nhds.2
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (P.vert_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [P.germ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with h fact off
  rw [zero,sub_zero,fact.2]
  simp [smul_eq_mul,show h≠0 from off]

theorem apex_transverse_to_scaled_planes {K : AnalyticKnot} {t p : ℝ}
    (P : ApexHit K t p) (C : ℝ → Space) (cont : ContinuousAt C 0)
    (vertical : C 0 2≠0) {h : ℝ → ℝ} (ht : Tendsto h (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      scaledPlane e (C e) (deriv K.curve (t+h e))≠0 := by
  have dc : Continuous (deriv K.curve) :=
    (K.analytic.contDiff (n:=1)).continuous_deriv (by norm_num)
  have kd : HasDerivAt K.curve (deriv K.curve t) t :=
    (K.analytic t trivial).differentiableAt.hasDerivAt
  have zd : HasDerivAt (fun s => K.curve s 2) ((deriv K.curve t) 2) t := by
    let Z : Space →L[ℝ] ℝ := EuclideanSpace.proj 2
    exact Z.hasFDerivAt.comp_hasDerivAt t kd
  have zvalue : (deriv K.curve t) 2=P.vertical 0 := zd.unique P.hasDerivAt_vertical
  have time : Tendsto (fun e => t+h e) (𝓝[>] 0) (𝓝 t) := by
    simpa using! (tendsto_const_nhds (x:=t)).add ht
  have derivative (j : Fin 3) :
      Tendsto (fun e => deriv K.curve (t+h e) j) (𝓝[>] 0) (𝓝 (deriv K.curve t j)) :=
    (((EuclideanSpace.proj j).continuous.comp dc).tendsto t).comp time
  have coeff (j : Fin 3) : Tendsto (fun e => C e j) (𝓝[>] 0) (𝓝 (C 0 j)) :=
    ((EuclideanSpace.proj j).continuous.continuousAt.comp cont).tendsto.mono_left nhdsWithin_le_nhds
  have et : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have lim := ((((et.pow 2).mul (coeff 0)).mul (derivative 0)).add
    ((et.mul (coeff 1)).mul (derivative 1))).add ((coeff 2).mul (derivative 2))
  simp only [zero_pow (by norm_num : 2≠0),zero_mul,zero_add,zvalue] at lim
  exact lim.eventually_ne (mul_ne_zero vertical P.exits)

theorem independent_pair_of_xyDet {L R D : Space} (det : xyDet L R D≠0) :
    LinearIndependent ℝ ![R-L,D] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have ex := congrArg (fun X : Space => X 0) eq
  have ey := congrArg (fun X : Space => X 1) eq
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,PiLp.zero_apply,smul_eq_mul] at ex ey
  have k0 : k 0*xyDet L R D=0 := by
    dsimp [xyDet]
    linear_combination D 1*ex-D 0*ey
  have k1 : k 1*xyDet L R D=0 := by
    dsimp [xyDet]
    linear_combination (R 0-L 0)*ey-(R 1-L 1)*ex
  fin_cases i
  · exact (mul_eq_zero.mp k0).resolve_right det
  · exact (mul_eq_zero.mp k1).resolve_right det

theorem xyDet_scalePoint (e : ℝ) (L R D : Space) :
    xyDet (scalePoint e L) (scalePoint e R) (scalePoint e D)=xyDet L R D/e := by
  simp [xyDet,scalePoint]
  ring

end
end Trefoil.Cone
