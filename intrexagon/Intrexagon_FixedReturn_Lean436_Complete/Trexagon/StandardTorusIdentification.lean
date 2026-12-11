import TrexagonCompat
import StandardTorusTrace
import StandardTorusSheetMatch
import StandardTorusCrossingOrder

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set Diagram.StandardMatch

theorem standard_is_mirror_trefoil :
    AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil true) := by
  obtain ⟨F,motion,tri,pent⟩ := matched_torus_sheets
  exact standard_isotopic_of_marks F motion tri pent matched_height_order

theorem standard_torus_identification :
    ∃ m, AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil m) :=
  ⟨true,standard_is_mirror_trefoil⟩

end Trefoil.OneHole.Extraction.SideDiagram
