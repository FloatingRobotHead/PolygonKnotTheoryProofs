import TrexagonCompat
import TrexagonDirectPhysicalHeight

namespace Trefoil.OneHole.Extraction
open Set Filter Nondevelopable
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

theorem SourceBumps.physical_corner_orientation {n : ℕ} (D : SourceBumps K a t n)
    (F : WallData K a t) {ρ : ℝ} (rp : 0<ρ) :
    ∀ᶠ s in 𝓝[≠] t, ∀ j : Fin n,
      let ν := F.coord 2 (D.chart j).normal - F.x (D.site j)*F.coord 1 (D.chart j).normal
      let A := SourceBumps.corner ρ (D.physicalBits s) j
      (0<A*ν ↔ (s-t)*F.endSpeed<0) ∧ (A*ν<0 ↔ 0<(s-t)*F.endSpeed) := by
  classical
  apply Filter.eventually_all.mpr
  intro j
  have hj : D.site j∈physicalSites K a t := D.covers ▸ mem_range_self j
  filter_upwards [(D.chart j).wall_height_side F hj] with s side
  let ν := F.coord 2 (D.chart j).normal - F.x (D.site j)*F.coord 1 (D.chart j).normal
  have side' : 0<((s-t)*F.endSpeed)*(ν*(D.chart j).height s) := by
    simpa only [mul_assoc,ν] using! side
  simpa only [SourceBumps.corner,SourceBumps.physicalBits,decide_eq_true_eq] using!
    Trefoil.DirectCalculus.signed_frozen_amplitude rp side'

end
end Trefoil.OneHole.Extraction
