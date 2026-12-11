import TrexagonCompat
import RegularSourceSide
import RegularCylinder
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology

noncomputable section

theorem LateralHit.hasDerivAt_transverse {K : AnalyticKnot} {i x p : ℝ}
    (G : LateralHit K i x p) :
    HasDerivAt (fun s => K.curve s 1) (G.velocity 0) i := by
  have at0 := G.germ.self_of_nhds
  have zero : K.curve i 1 = 0 := by simpa using! at0.1
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (G.vel_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [G.germ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with h fact off
  rw [zero,sub_zero,fact.1]
  simp [smul_eq_mul,show h ≠ 0 from off]

theorem LateralHit.longitudinal_window {K : AnalyticKnot} {i x p ε : ℝ}
    (G : LateralHit K i x p) (hx : x ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) :
    ∃ (shear l r : ℝ), i-ε < l ∧ l < i ∧ i < r ∧ r < i+ε ∧
      StrictMonoOn (fun s => K.curve s 0+shear*K.curve s 1) (Icc l r) ∧
      (∀ s ∈ Icc l r, K.curve s 0+shear*K.curve s 1 ∈ Ioo (0:ℝ) 1) ∧
      (∀ s ∈ Icc l r, ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ < 1) ∧
      (∀ s ∈ Icc l r, s ≠ i → K.curve s 1 ≠ 0) ∧
      deriv (fun s => K.curve s 0+shear*K.curve s 1) i=1 ∧
      ∀ s ∈ Icc l r, 1/2 < deriv (fun s => K.curve s 0+shear*K.curve s 1) s := by
  let shear := (1-deriv (fun s => K.curve s 0) i)/G.velocity 0
  let f (s : ℝ) := K.curve s 0+shear*K.curve s 1
  have A (s : ℝ) : AnalyticAt ℝ f s :=
    (K.coordAt 0 s).add (analyticAt_const.mul (K.coordAt 1 s))
  have derivative : deriv f i = 1 := by
    have hd := ((K.coordAt 0 i).differentiableAt.hasDerivAt.add
      (G.hasDerivAt_transverse.const_mul shear)).deriv
    change deriv f i = _ at hd
    rw [hd]
    dsimp [shear]
    field_simp [G.transverse] <;> ring
  have at0 := G.germ.self_of_nhds
  have y0 : K.curve i 1 = 0 := by simpa using! at0.1
  have z0 : K.curve i 2 = 0 := by simpa using! at0.2
  have fi : f i=x := by simp [f,G.level,y0]
  have normc : ContinuousAt (fun s => ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖) i := by
    apply ContinuousAt.norm
    change ContinuousAt (Complex.equivRealProdCLM.symm ∘
      (fun s => (K.curve s 1,K.curve s 2))) i
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((K.coordAt 1 i).continuousAt.prodMk (K.coordAt 2 i).continuousAt)
  have small : ∀ᶠ s in 𝓝 i, ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ < 1 :=
    normc.eventually_lt_const (by dsimp only; rw [y0,z0]; change ‖(0:ℂ)‖ < 1; simp)
  have positive : ∀ᶠ s in 𝓝 i, 1/2 < deriv f s :=
    continuousAt_const.eventually_lt (A i).deriv.continuousAt (by rw [derivative]; norm_num)
  have inside : ∀ᶠ s in 𝓝 i, f s ∈ Ioo (0:ℝ) 1 :=
    (A i).continuousAt.eventually (isOpen_Ioo.mem_nhds (fi ▸ hx))
  have nonzero : ∀ᶠ s in 𝓝 i, s ≠ i → K.curve s 1 ≠ 0 := by
    have fact : ∀ᶠ s in 𝓝 i,
        K.curve s 1=(s-i)*G.velocity (s-i) ∧ G.velocity (s-i) ≠ 0 := by
      have shift : Tendsto (fun s : ℝ => s-i) (𝓝 i) (𝓝 0) := by
        have c : ContinuousAt (fun s : ℝ => s-i) i := continuousAt_id.sub continuousAt_const
        simpa using! c.tendsto
      filter_upwards [shift.eventually G.germ,
        shift.eventually (G.vel_cont.eventually_ne G.transverse)] with s h nz
      exact ⟨by simpa using! h.1,nz⟩
    filter_upwards [fact] with s h ne
    rw [h.1]
    exact mul_ne_zero (sub_ne_zero.mpr ne) h.2
  obtain ⟨δ,hδ,good⟩ := Metric.mem_nhds_iff.mp
    (positive.and (inside.and (small.and nonzero)))
  let radius := min (δ/2) (ε/2)
  have hp : 0 < radius := lt_min (half_pos hδ) (half_pos hε)
  have hd : radius < δ := (min_le_left ..).trans_lt (half_lt_self hδ)
  have he : radius < ε := (min_le_right ..).trans_lt (half_lt_self hε)
  have valid (s : ℝ) (hs : s ∈ Icc (i-radius) (i+radius)) :
      1/2 < deriv f s ∧ f s ∈ Ioo (0:ℝ) 1 ∧
      ‖(⟨K.curve s 1,K.curve s 2⟩ : ℂ)‖ < 1 ∧
      (s ≠ i → K.curve s 1 ≠ 0) := by
    apply good
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  refine ⟨shear,i-radius,i+radius,by linarith,by linarith,by linarith,by linarith,?_,
    fun s hs => (valid s hs).2.1,fun s hs => (valid s hs).2.2.1,
    fun s hs => (valid s hs).2.2.2,derivative,fun s hs => (valid s hs).1⟩
  exact strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun s _ => (A s).continuousAt.continuousWithinAt)
    (fun s hs => lt_trans (by norm_num) (valid s (interior_subset hs)).1)

def sourceSlabChart (shear L R : ℝ) (gap : L < R) : Space ≃ₜ ℝ × ℂ where
  toFun v := ((v 0+shear*v 1-L)/(R-L),⟨v 1,v 2⟩)
  invFun z := !₂[L+(R-L)*z.1-shear*z.2.re,z.2.re,z.2.im]
  left_inv v := by
    ext j
    fin_cases j <;> simp
    field_simp [(sub_pos.mpr gap).ne'] <;> ring
  right_inv z := by
    apply Prod.ext
    · simp
      field_simp [(sub_pos.mpr gap).ne'] <;> ring
    · exact Complex.ext rfl rfl
  continuous_toFun := by
    apply Continuous.prodMk (by fun_prop)
    change Continuous (Complex.equivRealProdCLM.symm ∘ (fun v : Space => (v 1,v 2)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop

end
end Trefoil.Cone
