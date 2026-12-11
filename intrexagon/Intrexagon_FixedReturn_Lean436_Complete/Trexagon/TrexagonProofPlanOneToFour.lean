import TrexagonCompat
import Trefoil.BandGraphAtLoss
import Trefoil.MarkedSweep
import Trefoil.RailBandSeparator
import Trefoil.SplitUnknotDisk
import Trefoil.SplitRailArc
import Trefoil.CommonSurgery
import Trefoil.RuledBandSphere
import Trefoil.UnknotRailSphere
import Trefoil.SelectedIsolatedObstruction
import Trefoil.SpectatorSecantCrossing
import Trefoil.SpectatorEventOrder
import Trefoil.PhysicalRadialObstruction
import Trefoil.IsolatedBandSphere
import Trefoil.PhysicalCrossingConvexHulls
import Trefoil.PrivateReturnBand
import Trefoil.SpectatorReturnSection
import Trefoil.SpectatorHeightWindows
import Trefoil.IsolatedSplitPassage
import Trefoil.MatchedCrossingExterior
import Trefoil.FourMarkedSmoothing
import Trefoil.SingleSiteEndpointFocus
import Trefoil.LocalProductCrossing
import Trefoil.CrossingBandShell
import Trefoil.SphericalRailMotion
import Trefoil.SpectatorSphereCuts
import Trefoil.IntermediateSingleSite
import Trefoil.ClassifiedLoss
import Trefoil.AccessiblePhysicalSmoothing
import Trefoil.BandTwistOffSphere
import Trefoil.SingleOrdinaryCrossing
import Trefoil.RulingKinematics
import Trefoil.LabeledSourceSmoothing
import Trefoil.MarkedSmoothingMotion
import Trefoil.ThinBandSpanningArc
import Trefoil.SingleSitePassage
import Trefoil.SingleSitePhysicalSplit
import Trefoil.RulingSpeeds
import Trefoil.CentralPrivateSmoothing
import Trefoil.TangentRulingBranch
import Trefoil.FullBandSpanningArc

namespace Trefoil.OneHole.Extraction
open Set Tangle

theorem single_transverse_comparisons_at_one_event (K : AnalyticKnot)
    (noHex : ¬ HasTrefoilHexagon K) {a t i : ℝ} (span : t < a+1)
    (site : i ∈ physicalSites K a t) (single : ∀ j ∈ physicalSites K a t, j = i)
    (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a, deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a, deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : Event K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ C : MarkedCrossingChart E.toCrossingWindow, C.i = i ∧
        (∀ e, range (C.smoothingCircle E.b e) = C.sourceWithConnector e) ∧
        let l := (E.D.cut i).1
        let r := (E.D.cut i).2
        let X := edge (K.curve l) (K.curve r) C.v
        SphereSeparated (closedArc K E.a l) (closedArc K r E.b) ∧
          ∀ g ∈ Ioo (0:ℝ) 1, SphereSeparated
            (K.curve '' Icc E.a l ∪ cornerArc X (K.curve E.a) (K.curve l) g '' Icc (-1:ℝ) 1)
            (K.curve '' Icc r E.b ∪ cornerArc X (K.curve E.b) (K.curve r) g '' Icc (-1:ℝ) 1) := by
  obtain ⟨ε,ep,restore⟩ := single_transverse_corner_loops_split K noHex span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc fan
  obtain ⟨_,_,_,split,v,hv,w,hw,hit,corners⟩ := restore E loc
  obtain ⟨C,ci,traces⟩ := MarkedCrossingChart.single_site_chart_circles loc single fan
  refine ⟨C,ci,fun e => (traces e).1,split,?_⟩
  subst i
  rw [C.center_eq_of_hit hv hw hit]
  exact corners

end Trefoil.OneHole.Extraction
