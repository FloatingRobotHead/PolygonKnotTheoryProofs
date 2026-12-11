import TrexagonCompat
import Trefoil.StationaryBandedCube
import Trefoil.MovingFocusSection
import Trefoil.MovingFocusBandWitness

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9 FocusCases PhysicalWall
open scoped Topology
open private finite_positive_lower from RegularGeneralFinite
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

structure StationaryEventSphere (E : Event K) (j : ℝ) where
  chart : MarkedCrossingChart E.toCrossingWindow
  active : chart.i=j
  fan : Slide.SourceFan K E.a E.b
  W : Space ≃ₜ Space
  radius : ℝ
  positive : 0<radius
  inside : MapsTo W (chart.componentTrace E.b true ∪ orderedClosedRooms E j true) (ball 0 radius)
  outside : MapsTo W (chart.componentTrace E.b false ∪ orderedClosedRooms E j false) (closedBall 0 radius)ᶜ
  interval : ∃ h>0, E.p≤E.b-h ∧ E.b+h≤E.q ∧
    ∀ s∈Ioo (E.b-h) (E.b+h), LabelledSmoothingSlice chart W radius s

theorem stationary_event_spheres {n : ℕ} (P : StationaryResolutionCube K a t n)
    (D : ContactRuling K a t) (sel : Selected K a t i)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (aligned : Aligned (source K a t) (axis K a t)) :
    ∃ δ>0, ∀ j : Fin n, ∀ E : Event K, LocalizedLoss K a t (P.diagram.site j) δ E →
      Nonempty (StationaryEventSphere E (P.diagram.site j)) := by
  have site (j : Fin n) : P.diagram.site j∈physicalSites K a t := P.diagram.covers ▸ mem_range_self j
  choose d dp every using fun j : Fin n => aligned_smoothing_and_rooms_every_event D sel.anchor
    sel.loss.in_source_turn sel.exposed (site j) kn nh aligned
  obtain ⟨δ,pos,small⟩ := finite_positive_lower d dp
  refine ⟨δ,pos,?_⟩
  intro j E loc
  have same : E.a=a := loc.anchor
  obtain ⟨C,caps⟩ := exposed_event_straight_caps E (same.symm ▸ sel.exposed)
  obtain ⟨W,r,rp,into,out⟩ := every j E (loc.mono (small j).le) C caps
  obtain ⟨fan⟩ := sourceFan_at_localized_event D loc
  exact ⟨⟨C,C.active_site_eq loc,fan,W,r,rp,into,out,labelled_smoothing_interval C W
    (fun _ h => into (Or.inl h)) (fun _ h => out (Or.inl h))⟩⟩

theorem StationaryEventSphere.contradicts_comparison {E : Event K} {j : ℝ}
    (S : StationaryEventSphere E j) (B : OrdinarySplitComparison E.toCrossingWindow) : False := by
  have traces := S.chart.smoothingCircles_trace.self_of_nhds.1
  have link : SphereSeparated (range (S.chart.smoothingCircle E.b true))
      (range (S.chart.smoothingCircle E.b false)) := by
    rw [(traces true).2,(traces false).2]
    exact ⟨S.W,S.radius,S.positive,fun _ hx => S.inside (.inl hx),fun _ hx => S.outside (.inl hx)⟩
  obtain ⟨h,hp,status⟩ := B S.chart S.fan true link
  have early : Ioo (E.b-h) E.b∈𝓝[<] E.b := Ioo_mem_nhdsLT (sub_lt_self _ hp)
  have late : Ioo E.b (E.b+h)∈𝓝[>] E.b := Ioo_mem_nhdsGT (lt_add_of_pos_right _ hp)
  have regularL : Ioo E.p E.b∈𝓝[<] E.b := Ioo_mem_nhdsLT E.times.2.2.1
  have regularR : Ioo E.b E.q∈𝓝[>] E.b := Ioo_mem_nhdsGT E.times.2.2.2.1
  obtain ⟨l,ln,lr⟩ := (Filter.Eventually.and early regularL).exists
  obtain ⟨r,rn,rr⟩ := (Filter.Eventually.and late regularR).exists
  exact E.after r rr ((status l ln r rn).mp (E.before l lr))

theorem StationaryEventSphere.missing_spans {E : Event K} {j : ℝ} (S : StationaryEventSphere E j) :
    ∀ᶠ s in 𝓝[<] E.b, MissingPhysicalSpan S.chart S.W S.radius s :=
  missing_physical_span_on_left S.chart S.fan S.W S.positive
    (fun _ h => S.inside (.inl h)) (fun _ h => S.outside (.inl h))

end
end Trefoil.OneHole.Extraction.ProofBlocks
