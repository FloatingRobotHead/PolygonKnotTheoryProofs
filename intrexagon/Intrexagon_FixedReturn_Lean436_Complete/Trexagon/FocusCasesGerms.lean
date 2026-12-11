import TrexagonCompat
import FocusCasesSampling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Trefoil.FocusCases
open Set Filter Metric Cone
open scoped Topology
noncomputable section

def focalHit_of_orders (K : AnalyticKnot) (τ p : ℝ)
    (atX : K.curve τ 0=p)
    (orderY : (K.coordAt 1 τ).order=2)
    (orderZ : (K.coordAt 2 τ).order=3) : FocalHit K τ p := Classical.choice <| by
  obtain ⟨g,ag,_,ygerm⟩ := (K.coordAt 1 τ).order_eq_nat_iff.mp orderY
  obtain ⟨h,ah,hn,zgerm⟩ := (K.coordAt 2 τ).order_eq_nat_iff.mp orderZ
  have shift : Tendsto (fun s : ℝ => τ+s) (𝓝 0) (𝓝 τ) := by
    simpa using! (continuous_const.add continuous_id).tendsto (0:ℝ)
  refine ⟨⟨atX,fun s => g (τ+s),fun s => h (τ+s),?_,?_,?_,?_⟩⟩
  · exact ag.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero τ)
  · exact ah.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero τ)
  · simpa only [add_zero] using! hn
  · filter_upwards [shift.eventually ygerm,shift.eventually zgerm] with s ys zs
    exact ⟨by simpa only [smul_eq_mul,add_sub_cancel_left] using! ys,
      by simpa only [smul_eq_mul,add_sub_cancel_left] using! zs⟩

theorem FocalHit.transverse_derivatives {K : AnalyticKnot} {τ p : ℝ}
    (G : FocalHit K τ p) :
    HasDerivAt (fun s => K.curve s 1) 0 τ ∧ HasDerivAt (fun s => K.curve s 2) 0 τ := by
  have zero := G.germ.self_of_nhds
  simp only [add_zero,zero_pow (by decide : (2:ℕ)≠0),
    zero_pow (by decide : (3:ℕ)≠0),zero_mul] at zero
  have hr : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have Y : Tendsto (fun s => s*G.lateral s) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! hr.mul (G.lat_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have Z : Tendsto (fun s => s^2*G.vertical s) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (hr.pow 2).mul (G.vert_cont.tendsto.mono_left nhdsWithin_le_nhds)
  constructor
  · apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply Tendsto.congr' _ Y
    filter_upwards [G.germ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s germ nonzero
    have sn : s≠0 := nonzero
    simp only [smul_eq_mul,zero.1,sub_zero,germ.1]
    field_simp <;> ring
  · apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply Tendsto.congr' _ Z
    filter_upwards [G.germ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s germ nonzero
    have sn : s≠0 := nonzero
    simp only [smul_eq_mul,zero.2,sub_zero,germ.2]
    field_simp <;> ring
theorem FocalHit.longitudinal_derivative_ne_zero {K : AnalyticKnot} {τ p : ℝ}
    (G : FocalHit K τ p) : deriv (fun s => K.curve s 0) τ≠0 := by
  have coordinate (j : Fin 3) : deriv (fun s => K.curve s j) τ=deriv K.curve τ j :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j).hasFDerivAt.comp_hasDerivAt τ
      (K.analytic τ trivial).differentiableAt.hasDerivAt).deriv
  intro vanishes
  apply K.regular τ
  have transverse := G.transverse_derivatives
  ext j
  fin_cases j
  · exact (coordinate 0).symm.trans vanishes
  · exact (coordinate 1).symm.trans transverse.1.deriv
  · exact (coordinate 2).symm.trans transverse.2.deriv

theorem FocalHit.longitudinal_window {K : AnalyticKnot} {τ p : ℝ}
    (G : FocalHit K τ p) :
    ∃ direction r : ℝ, (direction=1 ∨ direction= -1) ∧ 0<r ∧
      StrictMonoOn (fun s => direction*K.curve s 0) (Icc (τ-r) (τ+r)) := by
  obtain ⟨direction,unit,positive⟩ : ∃ direction : ℝ,
      (direction=1 ∨ direction= -1) ∧ 0<direction*deriv (fun s => K.curve s 0) τ := by
    rcases lt_or_gt_of_ne G.longitudinal_derivative_ne_zero with neg|pos
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    · exact ⟨1,Or.inl rfl,by simpa using! pos⟩
  have continuousD : ContinuousAt (fun s => direction*deriv (fun u => K.curve u 0) s) τ :=
    (K.coordAt 0 τ).deriv.continuousAt.const_mul direction
  have near := continuousD.eventually (Ioi_mem_nhds positive)
  obtain ⟨R,Rp,inside⟩ := Metric.mem_nhds_iff.mp near
  let r := R/2
  have rp : 0<r := half_pos Rp
  refine ⟨direction,r,unit,rp,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s _ => (continuousAt_const.mul (K.coordAt 0 s).continuousAt).continuousWithinAt)
  intro s hs
  change 0 < deriv (fun y => direction * K.curve y 0) s
  rw [(((K.coordAt 0 s).differentiableAt.hasDerivAt).const_mul direction).deriv]
  apply inside
  rw [mem_ball,Real.dist_eq,abs_lt]
  rw [interior_Icc] at hs
  dsimp [r] at hs
  constructor <;> linarith [hs.1,hs.2]

end
end Trefoil.FocusCases
