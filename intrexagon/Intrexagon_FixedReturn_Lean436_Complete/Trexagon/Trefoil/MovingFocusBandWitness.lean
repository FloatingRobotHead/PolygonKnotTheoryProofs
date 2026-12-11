import TrexagonCompat
import Trefoil.PhysicalBandSphereData

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle
open scoped Topology
open private nonzero_of_model from Trefoil.IsolatedBandSphere
noncomputable section
variable {K : AnalyticKnot} {E : Event K}

structure MissingPhysicalSpan (C : MarkedCrossingChart E.toCrossingWindow)
    (W : Space ≃ₜ Space) (ρ s : ℝ) : Prop where
  left : s ∈ Ioo E.p E.b
  unknot : IsUnknot (E.D.family s)
  band : Topology.IsEmbedding (C.box s ∘ chordBand (C.height s))
  circles : ∀ e, Topology.IsEmbedding (C.smoothingCircle s e)
  surgery : bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
    range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)
  radius_pos : 0 < ρ
  inside : MapsTo W (range (C.smoothingCircle s true)) (ball 0 ρ)
  outside : MapsTo W (range (C.smoothingCircle s false)) (closedBall 0 ρ)ᶜ
  missing : ¬Nonempty (PhysicalBandSphereData (C.box s) (C.height s)
    (range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)))

theorem missing_physical_span_on_left (C : MarkedCrossingChart E.toCrossingWindow)
    (fan : Slide.SourceFan K E.a E.b) (W : Space ≃ₜ Space) {ρ : ℝ} (positive : 0 < ρ)
    (inside : MapsTo W (C.componentTrace E.b true) (ball 0 ρ))
    (outside : MapsTo W (C.componentTrace E.b false) (closedBall 0 ρ)ᶜ) :
    ∀ᶠ s in 𝓝[<] E.b, MissingPhysicalSpan C W ρ s := by
  have leftPunctured : 𝓝[<] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have leftWindow : Ioo E.p E.b ∈ 𝓝[<] E.b := Ioo_mem_nhdsLT E.times.2.2.1
  have rightWindow : Ioo E.b E.q ∈ 𝓝[>] E.b := Ioo_mem_nhdsGT E.times.2.2.2.1
  have safe := C.fixed_sphere_near_event_label true W ρ inside outside
  filter_upwards [leftWindow,C.local_tangle.filter_mono leftPunctured,
      C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds,
      safe.filter_mono nhdsWithin_le_nhds,physical_crossing_of_spanning_sphere C fan]
    with s left model traces sep crossing
  have early := (traces.1 false).2
  have late := (traces.1 true).2
  have surgery := sep.2.2 left.2.ne
  rw [←early,←late] at surgery
  have yes := E.before s left
  refine ⟨left,yes,(C.box s).isEmbedding.comp (chordBand_isEmbedding (nonzero_of_model model)),
    fun e => (traces.1 e).1,surgery,positive,?_,?_,?_⟩
  · simpa only [late] using! sep.1
  · simpa only [Bool.not_true,early] using! sep.2.1
  · intro existsSpan
    obtain ⟨span⟩ := (physical_sphere_iff_band_sphere surgery).mp existsSpan
    obtain ⟨r,move,after⟩ := (crossing.and rightWindow).exists
    exact E.after r after ((move span).symm.trans yes)

theorem incompatible_with_slice_spheres {C : MarkedCrossingChart E.toCrossingWindow}
    {W : Space ≃ₜ Space} {ρ : ℝ}
    (failure : ∀ᶠ s in 𝓝[<] E.b, MissingPhysicalSpan C W ρ s)
    (B : UnknottedSliceBandSpheres C true) : False := by
  have leftPunctured : 𝓝[<] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  obtain ⟨s,h,Bs⟩ := (failure.and (B.filter_mono leftPunctured)).exists
  have separated : SphereSeparated (range (C.smoothingCircle s true))
      (range (C.smoothingCircle s false)) := ⟨W,ρ,h.radius_pos,h.inside,h.outside⟩
  exact h.missing ((physical_sphere_iff_band_sphere h.surgery).mpr
    (Bs h.unknot h.band h.circles h.surgery separated))

end
end Trefoil.OneHole.Extraction.ProofBlocks
