import Intrexagon.FixedReturn.Recognition
import Intrexagon.FixedReturn.AnchoredRecognition
import Intrexagon.FixedReturn.ProjectedCrossing
import Intrexagon.FixedReturn.ChordCollisions
import Intrexagon.FixedReturn.RadialMotion
import Intrexagon.FixedReturn.Restoration
import Intrexagon.FixedReturn.Support
import Intrexagon.FixedReturn.AdvancingChord
import Intrexagon.FixedReturn.ConeClearance
import Intrexagon.FixedReturn.HeightGraph
import Intrexagon.FixedReturn.RetainedFamily
import Intrexagon.FixedReturn.GraphFamilyMotion
import Intrexagon.FixedReturn.OrderedChords
import Intrexagon.FixedReturn.OrderedSweep
import Intrexagon.FixedReturn.OrderedMotion
import Intrexagon.FixedReturn.ProtectedContraction
import Intrexagon.FixedReturn.PrescribedSeparator
import Intrexagon.FixedReturn.AnchoredCorner
import Intrexagon.FixedReturn.CornerClearance
import Intrexagon.FixedReturn.PhysicalResolution
import Intrexagon.FixedReturn.OriginalResolution
import Intrexagon.FixedReturn.StageAttachments
import Intrexagon.FixedReturn.ConeComparison
import Intrexagon.FixedReturn.ClearedSeparator
import Intrexagon.FixedReturn.ResolutionBall
import Intrexagon.FixedReturn.ShellResolution
import Intrexagon.FixedReturn.StageResolution
import Intrexagon.FixedReturn.SelectedResolutions
import Intrexagon.FixedReturn.ShellTraceExchange
import Intrexagon.FixedReturn.ResolutionProfile
import Intrexagon.FixedReturn.ClearingTransport
import Intrexagon.FixedReturn.LocalComparison
import Intrexagon.FixedReturn.StageComparison
import Intrexagon.FixedReturn.PreparationCones
import Intrexagon.FixedReturn.PreparationReturn
import Intrexagon.FixedReturn.PreparationPlanes
import Intrexagon.FixedReturn.PreparationGeometry
import Intrexagon.FixedReturn.PreparationStatus
import Intrexagon.FixedReturn.PreparationScale
import Intrexagon.FixedReturn.PreparationOrdered
import Intrexagon.FixedReturn.EndpointPerturbation
import Intrexagon.FixedReturn.FinitePrivateMotion
import Intrexagon.FixedReturn.OrderedSubfamily
import Intrexagon.FixedReturn.SupportedPruning
import Intrexagon.FixedReturn.PreparedEndpointPerturbation
import Intrexagon.FixedReturn.PreparedFamily
import Intrexagon.FixedReturn.PrunedComparison
import Intrexagon.FixedReturn.Conclusion

/-!
# The analytic fixed-return proof

This import collects the complete fixed-return formalization.  The endpoint
`Trefoil.FixedReturn.mainClaim` proves the project's original `MainClaim`.
Preparation from a knotted analytic curve, the generic fixed return,
anchored endpoint choices, supported-cut restoration, source-ordered event
selection, actual transverse resolutions, and the cone comparison are all
constructed in the imported modules.  The original public knot,
ambient-isotopy, and trefoil-hexagon definitions are unchanged.
-/
