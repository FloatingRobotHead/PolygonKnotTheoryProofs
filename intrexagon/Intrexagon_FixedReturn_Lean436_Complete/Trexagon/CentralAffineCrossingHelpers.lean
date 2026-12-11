import TrexagonCompat
import Trefoil.LocalCrossingBox

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology

open private Frame crossingCoordinates front_affine from Trefoil.PhysicalCrossingChart
open private inset from Trefoil.LocalCrossingBox

theorem crossingCoordinates_affine_zero (e d j sh : ℝ) (he : e ≠ 0)
    (p q : Frame) (t : ℝ) :
    crossingCoordinates e d j 0 sh he ((1-t) • p+t • q) =
      (1-t) • crossingCoordinates e d j 0 sh he p +
        t • crossingCoordinates e d j 0 sh he q := by
  apply Prod.ext
  · exact front_affine e d j 0 sh he p q t
  · apply Complex.ext <;>
      simp [crossingCoordinates, Pi.smul_apply, Complex.real_smul] <;> ring

theorem inset_affine_zero (h : ℝ) (hp : 0 < h) (p q : ℝ × ℂ) (t : ℝ) :
    inset h 0 hp ((1-t) • p+t • q) =
      (1-t) • inset h 0 hp p + t • inset h 0 hp q := by
  apply Prod.ext
  · simp [inset]; ring
  · apply Complex.ext <;> simp [inset, Complex.real_smul] <;> ring

end Trefoil.Tangle
