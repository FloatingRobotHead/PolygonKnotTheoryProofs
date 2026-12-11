import TrexagonCompat
import StationaryAlignedInterior
import StationaryAlignedSplitting

namespace Trefoil.Cone.StationaryInteriorGeometry
open Set Filter Metric PhysicalWall OneHole OneHole.Extraction
open scoped Topology

theorem protected_spectators {K : AnalyticKnot} {a t c u p : ℝ}
    (D : StationaryInteriorGeometry K a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    ∃ eps>0, ∀ center : Space, ‖center‖ ≤ eps →
      Disjoint (sweep center (cthickening eps
        (leftLoop (source K a t) (axis K a t) u p)))
        (cthickening eps (sites K a t (Ioc p 1))) ∧
      Disjoint (sweep center (cthickening eps (sites K a t (Ico 0 p))))
        (cthickening eps (rightLoop (source K a t) (axis K a t) u p)) :=
  PhysicalWall.protected_spectators K ha ht exposed (D.aligned ha ht noHexagon)
    hu hp hit

theorem fixed_event_protected_splittings {K : AnalyticKnot} {a t c i : ℝ}
    (D : StationaryInteriorGeometry K a t c)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHexagon : ¬HasTrefoilHexagon K)
    (site : i ∈ physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E) :
    ∃ p ∈ Ioo (0:ℝ) 1, K.curve i-K.curve t = p • axis K a t ∧
      ∃ eps>0, ∀ ρ>0, ∃ E : Event K, LocalizedLoss K a t i (min ρ eps) E ∧
        dist (eventMarks E i) ((a,i),(i,t)) < ρ ∧
        ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
          (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
          Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z :=
  fixed_event_protected_splittings_of_aligned ha ht exposed knotted noHexagon
    (D.aligned ha ht noHexagon) site windows

end Trefoil.Cone.StationaryInteriorGeometry
