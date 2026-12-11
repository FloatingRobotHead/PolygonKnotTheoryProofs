import TrexagonCompat
import TrexagonWallExclusions
import TrexagonDirectRankThreeSectors
import Trefoil.MixedInvertedSwitch

namespace Trefoil.RankThreeReversal
open Set DirectSectors Nondevelopable OneHole.Extraction OneHole.Extraction.Chunk9 OneHole.Extraction.ProofBlocks
noncomputable section

theorem four_contacts_on_wall {K : AnalyticKnot} {a d C B : ℝ}
    (R : FullLineTracking K a d) (F : WallData K a d) (rank : rulingDet K R.endpoint a ≠ 0)
    (uEq : F.U=deriv K.curve a) (wEq : F.W=deriv R.endpoint a • deriv K.curve d-deriv K.curve a)
    (hC : C ∈ physicalSites K a d) (hB : B ∈ physicalSites K a d)
    (cb : C<B) (inv : F.x B<F.x C) (mixed : F.color B ≠ F.color C) (no : ¬HasTrefoilHexagon K) :
    let L := orientedWallChart F C
    SectorConclusion (curveCoordinate K L a 0) (curveCoordinate K L a 1)
      (curveCoordinate K L a 2) a C B d ∧
    ∀ s ∈ Icc a d, (∃ x : ℝ, K.curve s=edge (K.curve a) (K.curve d) x) ↔
      s=a ∨ s=C ∨ s=B ∨ s=d := by
  apply wall_sectors_of_sampling_exclusions F hC hB cb inv
    (tracked_wall_tangent R F rank uEq wEq) _
    (wall_sampling_exclusions F hC hB cb inv mixed no)
  intro i hi j hj color position
  exact F.source_order hi hj color position no

theorem classified_four_contacts {K : AnalyticKnot} {a d i : ℝ}
    (D : ContactRuling K a d) (sel : Selected K a d i)
    (rank : rulingDet K D.tracking.endpoint a ≠ 0) (no : ¬HasTrefoilHexagon K)
    (unaligned : ¬Aligned (PhysicalWall.source K a d) (PhysicalWall.axis K a d)) :
    ∃ (F : WallData K a d) (C B : ℝ), C ∈ physicalSites K a d ∧ B ∈ physicalSites K a d ∧
      C < B ∧ F.x B < F.x C ∧ F.color B ≠ F.color C ∧
      (let L := orientedWallChart F C
       SectorConclusion (curveCoordinate K L a 0) (curveCoordinate K L a 1)
         (curveCoordinate K L a 2) a C B d) ∧
      ∀ s ∈ Icc a d, (∃ x : ℝ, K.curve s=edge (K.curve a) (K.curve d) x) ↔
        s=a ∨ s=C ∨ s=B ∨ s=d := by
  obtain ⟨F,uEq,wEq⟩ := D.nondevelopable_wallData sel.anchor sel.loss.in_source_turn.2 rank
  obtain ⟨C,hC,B,hB,cb,inv,mixed⟩ := mixed_inversion_of_unaligned F sel no unaligned
  have sectors := four_contacts_on_wall D.tracking F rank uEq wEq hC hB cb inv mixed no
  exact ⟨F,C,B,hC,hB,cb,inv,mixed,sectors⟩

end
end Trefoil.RankThreeReversal
