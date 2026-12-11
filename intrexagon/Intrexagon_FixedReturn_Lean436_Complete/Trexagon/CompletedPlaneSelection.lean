import TrexagonCompat
import PlaneAtMarks
import TrefoilSmoothedResolutions

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

theorem good_hits_accumulate : GoodHitsAccumulate := by
  intro K a l r b knotted pair
  let t : PlaneMarks := ![a,l,r,b]
  obtain ⟨_,_,_,_,⟨v,hv,w,hw,meet⟩,⟨u,um,trans⟩,_⟩ := pair
  obtain ⟨j,hj⟩ : ∃ i : Fin 4, t i=u := by
    rcases um with e|e|e|e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e.symm⟩
    · exact ⟨3,(show u=b from e).symm⟩
  have ind : LinearIndependent ℝ ![deriv K.curve (t j),
      K.curve (t 2)-K.curve (t 1),K.curve (t 3)-K.curve (t 0)] := by
    simpa only [hj] using! trans
  rw [Filter.Frequently, Metric.eventually_nhds_iff]
  rintro ⟨δ,hd,avoid⟩
  obtain ⟨G,s,_,h⟩ := good_plane_near_marks (nonplanar_of_knotted K knotted) t j hv hw meet ind hd
  have near (i : Fin 4) : dist (s i) (t i)<δ := by rw [Real.dist_eq]; exact (h i).1
  apply avoid (y:=((s 0,s 1),(s 2,s 3)))
  · change max (max (dist (s 0) (t 0)) (dist (s 1) (t 1)))
        (max (dist (s 2) (t 2)) (dist (s 3) (t 3)))<δ
    exact max_lt (max_lt (near 0) (near 1)) (max_lt (near 2) (near 3))
  · exact ⟨G,(h 0).2,(h 1).2,(h 2).2,(h 3).2⟩

theorem good_quad_selection : GoodQuadSelection := goodQuadSelection_of_good_hits good_hits_accumulate

theorem main_from_transfer_and_smoothed_classification (transfer : SmoothingTransfer)
    (classify : SmoothedResolutionClassification) : MainClaim :=
  main_from_transfer_selection_smoothed_classification transfer good_quad_selection classify

end Trefoil.OneHole.Extraction
