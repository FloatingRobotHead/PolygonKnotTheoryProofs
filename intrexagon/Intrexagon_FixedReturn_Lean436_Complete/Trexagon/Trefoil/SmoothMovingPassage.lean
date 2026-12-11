import TrexagonCompat
import Trefoil.PhysicalBandSphereData
import Trefoil.CommonMovingSmoothing
import Trefoil.OrdinaryBandPresentation
import PhysicalCornerReturn

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i ε : ℝ}

theorem smooth_classified_event_chart (D : ContactRuling K a t) (G : RegressionHit D.tracking)
    (selected : Selected K a t i) {E : Event K} (loc : LocalizedLoss K a t i ε E) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow, MovingEventInputs D G E C i ∧ C.SmoothGeometry ∧
      ∀ first : Bool, ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) →
        SphereSeparated (range (C.smoothingCircle s first)) (range (C.smoothingCircle s (!first))) →
        StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) first := by
  obtain ⟨fan⟩ := sourceFan_at_localized_event D loc
  obtain ⟨C,g⟩ := marked_crossing_chart_smooth_geometry E fan
  have label := C.active_site_eq loc
  exact ⟨C,⟨event_focus_labels D G selected loc C,spectatorProtection_compact loc,
    fun j mem diff => spectatorRoom_subset E mem (by simpa only [label] using! diff),
    by simpa only [label] using! activeRoom_disjoint_protection E loc.active.1,
    C.endCap_eq_physical_edge g.centralAffine⟩,g,C.labelled_band_sum_of_smooth_geometry g⟩

theorem compatible_spheres_of_standard_sums {E : CrossingWindow K} (C : MarkedCrossingChart E)
    (g : C.SmoothGeometry) (first : Bool)
    (build : ∀ᶠ s in 𝓝[≠] E.b, StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s))
      (C.smoothingCircle s) first → Nonempty (PhysicalBandSphereData (C.box s) (C.height s)
        (range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)))) :
    CompatibleSliceSpheres C first := by
  filter_upwards [C.labelled_band_sum_of_smooth_geometry g first,build] with s standard sphere
  exact fun unk _ _ _ split => sphere (standard unk split)

theorem strip_clearance_outside_cylinder_iff {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (g : C.SmoothGeometry) :
    CapStripClear C ↔ ∀ u ∈ Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint ((movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u) \
        (C.box E.b '' cylinder)) C.centralEditedExterior := by
  have exterior : C.centralEditedExterior ⊆ C.centralRemainder :=
    union_subset C.early_source_in_remainder C.late_source_in_remainder
  have inBox : Disjoint (C.box E.b '' cylinder) C.centralEditedExterior := g.centralDisjoint.mono_right exterior
  constructor
  · intro all u hu
    exact (all u hu).mono_left diff_subset
  · intro outside u hu
    apply disjoint_left.mpr
    intro x strip ext
    exact disjoint_left.mp (outside u hu) ⟨strip,fun box => disjoint_left.mp inBox box ext⟩ ext

end
end Trefoil.OneHole.Extraction.ProofBlocks
