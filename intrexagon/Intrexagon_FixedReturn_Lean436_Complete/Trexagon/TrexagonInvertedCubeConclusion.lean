import TrexagonCompat
import TrexagonRulingCubeJoin
import TrexagonDirectWallStatus

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Nondevelopable Chunk9 DirectSectors
open TrexagonTransfer.MarkedBandBall.DirectPin
noncomputable section

theorem inverted_cube_excluded {K : AnalyticKnot} {a t i : ℝ}
    (F : WallData K a t) (P : StationaryResolutionCube K a t 2)
    (sel : Selected K a t i) (order : P.diagram.site 0 < P.diagram.site 1)
    (inv : F.x (P.diagram.site 1) < F.x (P.diagram.site 0))
    (mixed : F.color (P.diagram.site 1) ≠ F.color (P.diagram.site 0))
    (sector : let L := orientedWallChart F (P.diagram.site 0)
      SectorConclusion (curveCoordinate K L a 0) (curveCoordinate K L a 1)
        (curveCoordinate K L a 2) a (P.diagram.site 0) (P.diagram.site 1) t)
    {R : ℝ} (inside : P.amplitude < R)
    (box : ∀ z : Fin 2 → ℝ, (∀ j, |z j| < R) →
      P.diagram.family.regularEdges (t,z) ∧
      ((∀ j, z j ≠ 0) → P.diagram.family.onlyJoins (t,z))) : False := by
  have nz : wallOrientation F (P.diagram.site 0) ≠ 0 := by
    unfold wallOrientation
    split <;> norm_num
  apply P.false_of_oriented_switches sel F (wallOrientation F (P.diagram.site 0)) nz
  exact P.diagram.ruling_cube_join F order inv mixed sector P.positive inside box

end
end Trefoil.OneHole.Extraction.DirectAligned
