import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/- Compatibility names for the analytic-order API used in the original proof.
   Every statement below follows from the corresponding mathlib 4.36 theorem. -/
open Filter
open scoped Topology

namespace AnalyticAt
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {z₀ : 𝕜}

noncomputable abbrev order (_hf : AnalyticAt 𝕜 f z₀) : ℕ∞ := analyticOrderAt f z₀

theorem order_eq_nat_iff (hf : AnalyticAt 𝕜 f z₀) {n : ℕ} :
    hf.order = n ↔ ∃ g : 𝕜 → E, AnalyticAt 𝕜 g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, f z = (z-z₀)^n • g z := hf.analyticOrderAt_eq_natCast

theorem order_eq_top_iff (hf : AnalyticAt 𝕜 f z₀) :
    hf.order = ⊤ ↔ ∀ᶠ z in 𝓝 z₀, f z = 0 := analyticOrderAt_eq_top

theorem order_ne_top_iff (hf : AnalyticAt 𝕜 f z₀) :
    hf.order ≠ ⊤ ↔ ∃ g : 𝕜 → E, AnalyticAt 𝕜 g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, f z = (z-z₀)^hf.order.toNat • g z := hf.analyticOrderAt_ne_top

theorem order_eq_zero_iff (hf : AnalyticAt 𝕜 f z₀) :
    hf.order = 0 ↔ f z₀ ≠ 0 := hf.analyticOrderAt_eq_zero
end AnalyticAt


/-- Continuity of a strict derivative, retained under the original API name. -/
theorem HasStrictDerivAt.continuousAt {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜}
    (h : HasStrictDerivAt f f' x) : ContinuousAt f x := h.hasDerivAt.continuousAt
