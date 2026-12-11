import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Ring
theorem environment_mathlib_control (x y : ℝ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring
#print axioms environment_mathlib_control
