import TrexagonCompat
import Trexagon
import RestoreSpectators

namespace Trefoil.OneHole.Extraction
open Set

theorem PrivateCut.geometry {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) : CutGeometry K a l r b :=
  ⟨cut.order.1,cut.order.2.1,cut.order.2.2.1,cut.order.2.2.2,
    cut.crosses,⟨b,by simp,cut.transverse⟩,cut.disjointLoops⟩

theorem trexagon_of_private_cut_hits {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (hits : CutHits K a l r b) : HasTrefoilHexagon K := by
  have geom := cut.geometry
  obtain ⟨ha,_,hr,hb⟩ := cut.hits
  obtain ⟨P,⟨v,hv,w,hw,pl,pa⟩,side|curve⟩ :=
    disk_piercing_of_cut_hits (nonplanar_of_cutGeometry geom) geom hits G ha hr hb
  · exact SideDiagram.side_target_of_piercing geom G ha hr hb hv hw pl pa side
      SideDiagram.standard_torus_identification
  · exact CurvedModel.curved_target_of_piercing geom G ha hr hb curve
      SideDiagram.standard_torus_identification

theorem protected_replacements_split {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K)
    {B C S' T' : Set Space} (bC : IsCompact B) (cC : IsCompact C)
    (moving : S' ⊆ closedArc K a l ∪ B) (stationary : T' ⊆ closedArc K r b ∪ C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C)
    (sc : IsCompact S') (tc : IsCompact T') (sn : S'.Nonempty) (apart : Disjoint S' T') :
    SphereSeparated S' T' := by
  by_contra linked
  exact noHexagon (trexagon_of_private_cut_hits cut
    (restored_extraction cut bC cC moving stationary early late sc tc sn apart linked))

end Trefoil.OneHole.Extraction
