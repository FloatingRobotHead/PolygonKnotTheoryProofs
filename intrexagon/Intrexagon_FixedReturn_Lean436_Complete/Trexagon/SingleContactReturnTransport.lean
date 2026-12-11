import TrexagonCompat
import PhysicalCornerLevels
import SingleContactPhysicalSmoothing

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section
open private same_event_crossing source_unchanged_off_single_cut from SingleContactPhysicalSmoothing

theorem localized_single_corner_return_transport (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀j∈physicalSites K a t,j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃δ>0,∀E : Event K,LocalizedLoss K a t i δ E →
      ∀C : Tangle.MarkedCrossingChart E.toCrossingWindow,C.SmoothGeometry →
      ∀u∈Ioo (0:ℝ) 1,∃ε>0,∃H : Space ≃ₜ Space,
        (∀x∈closedBall C.crossingPoint ε,H x=x) ∧
        H '' C.componentTrace E.b false=
          K.curve '' Icc E.a (E.D.cut C.i).1 ∪
            Tangle.cornerArc C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) u '' Icc (-1:ℝ) 1 ∧
        H '' C.componentTrace E.b true=
          K.curve '' Icc (E.D.cut C.i).2 E.b ∪
            Tangle.cornerArc C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) u '' Icc (-1:ℝ) 1 ∧
        H '' (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)=
          edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1 := by
  obtain ⟨δ,δp,straighten⟩ := straightening_at_single_transverse_contact
    K span site single exposed active moving
  refine ⟨δ,δp,?_⟩
  intro E loc C geometry u hu
  obtain ⟨v,hv,w,hw,hit,clear,_⟩ := straighten E loc
  have only : ∀j∈E.D.sites,j=i := fun j hj => single j ((loc.sites j).mp hj)
  have activeChart : C.i=i := only C.i C.site
  have samePoint := same_event_crossing C loc.active.1 hv hw hit
  obtain ⟨sameEarly,sameLate⟩ := source_unchanged_off_single_cut only
  have actualClear : Disjoint
      (Tangle.movingStrip C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) 0 u ∪
       Tangle.movingStrip C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) 0 u)
      (E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
       E.D.editedSource '' Icc (E.D.cut C.i).2 E.b) := by
    rw [activeChart,samePoint,sameEarly,sameLate]
    exact clear 0 u hu.2
  have first : E.D.editedSource '' Icc E.a (E.D.cut C.i).1=
      K.curve '' Icc E.a (E.D.cut C.i).1 := by rw [activeChart,sameEarly]
  have second : E.D.editedSource '' Icc (E.D.cut C.i).2 E.b=
      K.curve '' Icc (E.D.cut C.i).2 E.b := by rw [activeChart,sameLate]
  simpa only [first,second] using! C.physical_smoothing_to_clear_corner_level geometry hu actualClear

end
end Trefoil.OneHole.Extraction
