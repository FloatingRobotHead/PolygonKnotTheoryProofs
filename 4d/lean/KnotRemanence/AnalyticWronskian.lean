module

public import KnotRemanence.AnalyticDensity
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

/-- A vanishing Wronskian of globally real analytic functions gives a global
linear relation, including across the zeros of the denominator. -/
theorem analytic_wronskian_relation (f g : ℝ → ℝ)
    (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t)
    (hw : ∀ t, deriv f t * g t - f t * deriv g t = 0)
    (x : ℝ) (hx : g x ≠ 0) :
    ∀ t, f t * g x - f x * g t = 0 := by
  have hn := (hg x).continuousAt.eventually_ne hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hn
  let h : ℝ → ℝ := fun t => f t / g t
  have hd : DifferentiableOn ℝ h (Metric.ball x ε) := by
    intro t ht
    exact ((hf t).differentiableAt.div (hg t).differentiableAt (hb ht)).differentiableWithinAt
  have hz : EqOn (deriv h) 0 (Metric.ball x ε) := by
    intro t ht
    change deriv (fun t => f t / g t) t = 0
    rw [deriv_fun_div (hf t).differentiableAt (hg t).differentiableAt (hb ht), hw t]
    simp
  have he : (fun t => f t * g x - f x * g t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [Metric.ball_mem_nhds x hε] with t ht
    have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x ε).isPreconnected
      hd hz ht (Metric.mem_ball_self hε)
    change f t / g t = f x / g x at hc
    exact sub_eq_zero.mpr ((div_eq_div_iff (hb ht) hx).mp hc)
  have ha : AnalyticOnNhd ℝ (fun t => f t * g x - f x * g t) univ :=
    fun t _ => ((hf t).mul analyticAt_const).sub (analyticAt_const.mul (hg t))
  intro t
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ x) he (mem_univ t)

end
end KnotRemanence
