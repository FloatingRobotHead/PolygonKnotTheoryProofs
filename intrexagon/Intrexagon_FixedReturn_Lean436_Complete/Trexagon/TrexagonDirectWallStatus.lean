import TrexagonCompat
import Trefoil.StationaryCubeCompletion
import TrexagonDirectPhysicalCorners
import TrexagonDirectStatusSigns
import TrexagonDirectChamberSwitch

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Nondevelopable Chunk9
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

noncomputable def SourceBumps.wallNormalWeight (D : SourceBumps K a t 2)
    (F : WallData K a t) (j : Fin 2) : ℝ :=
  F.coord 2 (D.chart j).normal - F.x (D.site j)*F.coord 1 (D.chart j).normal

theorem StationaryResolutionCube.false_of_oriented_switches
    (P : StationaryResolutionCube K a t 2) (selected : Selected K a t i)
    (F : WallData K a t) (k : ℝ) (hk : k ≠ 0)
    (join : ∀ u v : ℝ, |u| = P.amplitude → |v| = P.amplitude →
      u*(k*P.diagram.wallNormalWeight F 0) < 0 →
      v*(k*P.diagram.wallNormalWeight F 1) < 0 →
      AmbientIsotopic (P.diagram.family.trace (t,![-u,-v]))
        (P.diagram.family.trace (t,![u,v]))) : False := by
  let A (s : ℝ) := SourceBumps.corner P.amplitude (P.diagram.physicalBits s)
  let T (b : Fin 2 → ℝ) := P.diagram.family.trace (t,b)
  have mag (s : ℝ) (j : Fin 2) : |A s j| = P.amplitude := by
    cases h : P.diagram.physicalBits s j <;> simp [A,SourceBumps.corner,h,abs_of_pos P.positive]
  apply DirectStatus.false_of_opposite_physical_samples F.endNonzero hk
    (P.diagram.wallNormalWeight F) A T mag (P.diagram.physical_corner_orientation F P.positive) _ join
  intro η hη
  obtain ⟨l,hl,r,hr,yes,no,_⟩ := P.opposite_corners selected hη
  exact ⟨l,hl,r,hr,yes,no⟩

theorem StationaryResolutionCube.false_of_two_geometric_switches
    (P : StationaryResolutionCube K a t 2) (selected : Selected K a t i)
    (F : WallData K a t) (k : ℝ) (hk : k ≠ 0) {R : ℝ} (inside : P.amplitude < R)
    (box : ∀ b : Fin 2 → ℝ, (∀ j, |b j| < R) →
      P.diagram.family.regularEdges (t,b) ∧ ((∀ j, b j ≠ 0) → P.diagram.family.onlyJoins (t,b)))
    (switches : ∀ u v : ℝ, |u| = P.amplitude → |v| = P.amplitude →
      u*(k*P.diagram.wallNormalWeight F 0) < 0 →
      v*(k*P.diagram.wallNormalWeight F 1) < 0 →
      (∀ᶠ d in 𝓝 (0:ℝ), d ≠ 0 →
        AmbientIsotopic (P.diagram.family.trace (t,![d,-v]))
          (P.diagram.family.trace (t,![-d,-v]))) ∧
      (∀ᶠ d in 𝓝 (0:ℝ), d ≠ 0 →
        AmbientIsotopic (P.diagram.family.trace (t,![u,d]))
          (P.diagram.family.trace (t,![u,-d])))) : False := by
  apply P.false_of_oriented_switches selected F k hk
  intro u v hu hv su sv
  obtain ⟨first,second⟩ := switches u v hu hv su sv
  exact (P.diagram.linked_chamber_switches P.positive inside hu hv box first second).2.2

end
end Trefoil.OneHole.Extraction
