import TrexagonCompat
import StationaryConeSampling
import DevelopableHeight

namespace Trefoil.Cone
open Set Filter
open scoped Topology

noncomputable section

theorem LateralHit.transverse_eventually {K : AnalyticKnot} {τ x p : ℝ}
    (G : LateralHit K τ x p) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, K.curve (τ+h) 1 ≠ 0 := by
  filter_upwards [G.germ.filter_mono nhdsWithin_le_nhds,
    (G.vel_cont.eventually_ne G.transverse).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with h fact velocity off
  rw [fact.1]
  exact mul_ne_zero off velocity

def LateralHit.toLateralGerm {K : AnalyticKnot} {τ x p : ℝ}
    (G : LateralHit K τ x p) : Developable.LateralGerm x (1/(p-x)) where
  x h := K.curve (τ+h) 0
  y h := K.curve (τ+h) 1
  z h := K.curve (τ+h) 2
  x_limit := by
    have c : ContinuousAt (fun h : ℝ => K.curve (τ+h) 0) 0 :=
      (K.coordAt 0 τ).continuousAt.comp_of_eq
        (continuousAt_const.add continuousAt_id) (add_zero _)
    simpa only [add_zero,G.level] using! c.tendsto.mono_left nhdsWithin_le_nhds
  height_limit := by
    have c : ContinuousAt (fun h : ℝ => G.height h/(G.velocity h)^2) 0 :=
      G.ht_cont.div (G.vel_cont.pow 2) (pow_ne_zero 2 G.transverse)
    have value : G.height 0 / (G.velocity 0)^2 = 1/(p-x) := by
      rw [G.quadratic,div_right_comm,div_self (pow_ne_zero 2 G.transverse)]
    have lim : Tendsto (fun h : ℝ => G.height h/(G.velocity h)^2)
        (𝓝[≠] 0) (𝓝 (1/(p-x))) := by
      rw [←value]
      exact c.tendsto.mono_left nhdsWithin_le_nhds
    apply lim.congr'
    filter_upwards [G.germ.filter_mono nhdsWithin_le_nhds,
      (G.vel_cont.eventually_ne G.transverse).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h fact velocity off
    rw [fact.1,fact.2]
    field_simp [show h ≠ 0 from off,velocity] <;> ring
theorem regular_source_same_side {K : AnalyticKnot} {t i x p : ℝ}
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x) (hx : x ∈ Ioo (0:ℝ) 1)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p) :
    let k := p*(1-x)/((p-1)*(p-x))
    ∀ᶠ w : ℝ × ℝ in (𝓝[≠] 0) ×ˢ (𝓝[≠] 0),
      ∀ u : ℝ,
        K.curve (i+w.2) 0 = u*K.curve (t+w.1) 0 →
        K.curve (i+w.2) 1 = u*K.curve (t+w.1) 1 →
        0 < k*(u*K.curve (t+w.1) 2-K.curve (i+w.2) 2) := by
  have denom1 : p + -1 ≠ 0 := by simpa using! sub_ne_zero.mpr p1
  have denomx : p + -1*x ≠ 0 := by simpa using! sub_ne_zero.mpr px
  have curvature1 : 2/(2*(p + -1)) = 1/(p-1) := by
    simp [div_mul_eq_div_div,sub_eq_add_neg]
  have curvaturex : 2/(2*(p + -1*x)) = 1/(p-x) := by
    simp [div_mul_eq_div_div,sub_eq_add_neg]
  let terminalGerm : Developable.LateralGerm 1 (2/(2*(p + -1))) :=
    { x := fun h => K.curve (t+h) 0
      y := fun h => K.curve (t+h) 1
      z := fun h => K.curve (t+h) 2
      x_limit := terminal.toLateralGerm.x_limit
      height_limit := by rw [curvature1]; exact terminal.toLateralGerm.height_limit }
  let siteGerm : Developable.LateralGerm x (2/(2*(p + -1*x))) :=
    { x := fun h => K.curve (i+h) 0
      y := fun h => K.curve (i+h) 1
      z := fun h => K.curve (i+h) 2
      x_limit := site.toLateralGerm.x_limit
      height_limit := by rw [curvaturex]; exact site.toLateralGerm.height_limit }
  have side := Developable.regular_site_same_side p0 denom1 denomx
    (by norm_num : (2:ℝ) ≠ 0) hx terminalGerm siteGerm
  have coefficient : 2*p*(1-x)/(2*(p + -1)*(p + -1*x)) =
      p*(1-x)/((p-1)*(p-x)) := by
    calc
      _ = (2*(p*(1-x)))/(2*((p-1)*(p-x))) := by congr 1 <;> ring
      _ = _ := mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
  have transverse := terminal.transverse_eventually
  filter_upwards [side,transverse.prod_mk (Filter.Eventually.of_forall
    (fun _ : ℝ => True.intro))] with w comparison nonzero
  intro u xeq yeq
  have h := comparison u xeq yeq nonzero.1
  simpa only [coefficient] using! h

theorem regular_return_edge_same_side {K : AnalyticKnot} {a t i x p : ℝ}
    (anchor : K.curve a = 0)
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x) (hx : x ∈ Ioo (0:ℝ) 1)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p) :
    let k := p*(1-x)/((p-1)*(p-x))
    ∀ᶠ w : ℝ × ℝ in (𝓝[≠] 0) ×ˢ (𝓝[≠] 0),
      ∀ u : ℝ,
        (edge (K.curve a) (K.curve (t+w.1)) u) 0 = K.curve (i+w.2) 0 →
        (edge (K.curve a) (K.curve (t+w.1)) u) 1 = K.curve (i+w.2) 1 →
        0 < k*((edge (K.curve a) (K.curve (t+w.1)) u) 2-
          K.curve (i+w.2) 2) := by
  have coordinate (s u : ℝ) (j : Fin 3) :
      (edge (K.curve a) (K.curve s) u) j = u*K.curve s j := by
    simp [edge,anchor,PiLp.add_apply,PiLp.smul_apply]
  filter_upwards [regular_source_same_side p0 p1 px hx terminal site] with w h
  intro u xeq yeq
  simp only [coordinate] at xeq yeq ⊢
  exact h u xeq.symm yeq.symm

end
end Trefoil.Cone
