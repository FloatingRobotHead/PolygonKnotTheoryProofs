import TrexagonCompat
import CurvedModelClassification
import CompletedPlaneSelection

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

theorem hexagon_of_one_nonsplit_quad {K : AnalyticKnot}
    (hk : ¬ IsUnknot (range K.curve)) {a l r b : ℝ}
    (quad : NonsplitQuad K a l r b)
    (standard : ∃ n, AmbientIsotopic
      (range (polygonMap SideDiagram.standardVertices)) (torusTrefoil n)) :
    HasTrefoilHexagon K := by
  have np := nonplanar_of_knotted K hk
  obtain ⟨p,⟨G,ha,hl,hr,hb⟩,near⟩ :=
    ((good_hits_accumulate K a l r b hk quad).and_eventually
      (nearby_good_hits_are_nonsplit np quad)).exists
  have pair := near G ha hl hr hb
  obtain ⟨P,⟨v,hv,w,hw,pl,pa⟩,side|curve⟩ :=
    disk_piercing_of_good_cut np pair G ha hr hb
  · exact SideDiagram.side_standard_suffices np pair G ha hr hb hv hw pl pa side standard
  · exact CurvedModel.curved_standard_suffices np pair G ha hr hb curve standard

theorem main_from_transfer_and_standard (transfer : SmoothingTransfer)
    (standard : ∃ n, AmbientIsotopic
      (range (polygonMap SideDiagram.standardVertices)) (torusTrefoil n)) : MainClaim := by
  intro K hk
  obtain ⟨ev⟩ := ordinary_event K hk
  rcases transfer K hk ev with pair | done
  · obtain ⟨_,_,_,near⟩ := pair
    obtain ⟨_,_,_,_,_,_,_,_,quad⟩ := near 1 one_pos
    exact hexagon_of_one_nonsplit_quad hk quad standard
  · exact done

theorem main_from_one_pair_and_standard
    (pair : ∀ K : AnalyticKnot, ¬ IsUnknot (range K.curve) →
      HasTrefoilHexagon K ∨ ∃ a l r b, NonsplitQuad K a l r b)
    (standard : ∃ n, AmbientIsotopic
      (range (polygonMap SideDiagram.standardVertices)) (torusTrefoil n)) : MainClaim := by
  intro K hk
  rcases pair K hk with done | ⟨a,l,r,b,quad⟩
  · exact done
  · exact hexagon_of_one_nonsplit_quad hk quad standard

end Trefoil.OneHole.Extraction
