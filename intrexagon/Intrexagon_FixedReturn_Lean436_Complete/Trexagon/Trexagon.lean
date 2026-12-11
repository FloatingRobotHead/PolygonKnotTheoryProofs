import TrexagonCompat
import TrexagonAssembly
import RationalModelWitness
import StandardTorusIdentification
import TransferProgress

namespace Trefoil.OneHole.Extraction
open Set

theorem trexagon_of_nonsplit_quad {K : AnalyticKnot} {a l r b : ℝ}
    (q : NonsplitQuad K a l r b) : HasTrefoilHexagon K := by
  obtain ⟨t,order,span,emb,m,iso⟩ := inscribed_model_of_nonsplit_quad q
  have image := CurvedModel.ambient_image (AffineHexagon.mirrorHomeomorph m)
    SideDiagram.standard_is_mirror_trefoil
  change AmbientIsotopic (AffineHexagon.mirrorPoint m '' _)
    (AffineHexagon.mirrorPoint m '' torusTrefoil true) at image
  rw [AffineHexagon.mirror_torus] at image
  exact hexagon_of_cyclic_source_order K t order span emb _ (iso.trans image)

theorem private_loops_split_of_no_trexagon {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (none : ¬HasTrefoilHexagon K) :
    SphereSeparated (closedArc K a l) (closedArc K r b) := by
  by_contra ns
  exact none (trexagon_of_nonsplit_quad (cut.nonsplitQuad ns))

theorem main_from_smoothing_transfer (transfer : SmoothingTransfer) : MainClaim :=
  main_from_transfer_and_standard transfer SideDiagram.standard_torus_identification

end Trefoil.OneHole.Extraction
