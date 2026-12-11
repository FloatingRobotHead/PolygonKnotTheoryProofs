import TrexagonCompat
import RegularFanCoordinates

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem SourceFan.generator_interval_bounds {K : AnalyticKnot} {a b : ℝ}
    (F : SourceFan K a b) (ordinary : deriv F.h b ≠ 0) :
    ∃ (r : ℝ) (D M : ℝ≥0), 0 < r ∧
      (∀ z ∈ Icc (F.h b-r) (F.h b+r), HasDerivAt F.V (deriv F.V z) z) ∧
      (∀ z ∈ Icc (F.h b-r) (F.h b+r), ‖deriv F.V z‖ ≤ (M:ℝ)) ∧
      LipschitzOnWith D (deriv F.V) (Icc (F.h b-r) (F.h b+r)) := by
  have A := F.analytic_generator ordinary
  obtain ⟨D,U,hU,dLip⟩ := (A.deriv.contDiffAt (n := 1)).exists_lipschitzOnWith
  let M : ℝ≥0 := ‖deriv F.V (F.h b)‖₊+1
  have bound : ∀ᶠ z in 𝓝 (F.h b), ‖deriv F.V z‖ < (M:ℝ) :=
    A.deriv.continuousAt.norm.eventually_lt_const (by
      dsimp [M]
      linarith)
  obtain ⟨δ,hδ,window⟩ := Metric.mem_nhds_iff.mp
    (A.eventually_analyticAt.and (bound.and hU))
  have inside (z : ℝ) (hz : z ∈ Icc (F.h b-δ/2) (F.h b+δ/2)) :
      AnalyticAt ℝ F.V z ∧ ‖deriv F.V z‖ < (M:ℝ) ∧ z ∈ U := by
    apply window
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  refine ⟨δ/2,D,M,half_pos hδ,?_,?_,?_⟩
  · intro z hz
    exact (inside z hz).1.differentiableAt.hasDerivAt
  · intro z hz
    exact (inside z hz).2.1.le
  · exact dLip.mono (fun z hz => (inside z hz).2.2)

end
end Trefoil.Slide
