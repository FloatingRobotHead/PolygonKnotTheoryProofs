import TrexagonCompat
import Trefoil.MovingFocusEventComparison

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

structure PhysicalBandSphereData (D : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (S : Set Space) where
  W : Space ≃ₜ Space
  radius : ℝ
  positive : 0 < radius
  avoids : ∀ x ∈ S, ‖W x‖ ≠ radius
  arc : C(Time,Time × Time)
  embedded : Topology.IsEmbedding arc
  start : (arc 0).2 = 0
  finish : (arc 1).2 = 1
  interior : ∀ u : Time, u ≠ 0 → u ≠ 1 → (arc u).2.val ∈ Ioo (0:ℝ) 1
  intersection : W ⁻¹' sphere 0 radius ∩ range (D ∘ chordBand k) =
    range (D ∘ chordBand k ∘ arc)
  derivative : (ℝ × ℂ) →L[ℝ] ℝ
  regular : HasStrictFDerivAt (fun p => ‖W (D p)‖) derivative ((arc 0).1.val,0)
  transverse : derivative (1,0) ≠ 0

theorem physical_band_intersection_iff {D : (ℝ × ℂ) ≃ₜ Space} {k r : ℝ}
    (W : Space ≃ₜ Space) (arc : C(Time,Time × Time)) :
    (W ⁻¹' sphere 0 r ∩ range (D ∘ chordBand k) = range (D ∘ chordBand k ∘ arc)) ↔
    (sphere 0 r ∩ range ((D.trans W) ∘ chordBand k) =
      range ((D.trans W) ∘ chordBand k ∘ arc)) := by
  constructor
  · intro eq
    ext y
    constructor
    · rintro ⟨on,p,rfl⟩
      obtain ⟨u,hit⟩ := eq ▸ (show D (chordBand k p) ∈ W ⁻¹' sphere 0 r ∩ range (D ∘ chordBand k)
        from ⟨on,p,rfl⟩)
      exact ⟨u,congrArg W hit⟩
    · rintro ⟨u,rfl⟩
      have src : (D ∘ chordBand k ∘ arc) u ∈ W ⁻¹' sphere 0 r ∩ range (D ∘ chordBand k) :=
        eq.symm ▸ mem_range_self u
      exact ⟨src.1,arc u,rfl⟩
  · intro eq
    ext x
    constructor
    · rintro ⟨on,p,rfl⟩
      obtain ⟨u,hit⟩ := eq ▸ (show W (D (chordBand k p)) ∈ sphere 0 r ∩ range ((D.trans W) ∘ chordBand k)
        from ⟨on,p,rfl⟩)
      exact ⟨u,W.injective hit⟩
    · rintro ⟨u,rfl⟩
      have src : (((D.trans W) ∘ chordBand k ∘ arc) u) ∈ sphere 0 r ∩ range ((D.trans W) ∘ chordBand k) :=
        eq.symm ▸ mem_range_self u
      exact ⟨src.1,arc u,rfl⟩

theorem physical_sphere_iff_band_sphere {D : (ℝ × ℂ) ≃ₜ Space} {k : ℝ} {S A : Set Space}
    (surgery : bandSmoothing (D ∘ chordBand k) S = A) :
    Nonempty (PhysicalBandSphereData D k A) ↔ Nonempty (TransverseBandSphere D k S) := by
  constructor
  · rintro ⟨P⟩
    let arc : SpanningBandIntersection (D.trans P.W) k P.radius :=
      ⟨P.arc,P.embedded,P.start,P.finish,P.interior,(physical_band_intersection_iff P.W P.arc).mp P.intersection⟩
    exact ⟨⟨P.W,P.radius,P.positive,fun x hx => P.avoids x (surgery ▸ hx),arc,P.derivative,P.regular,P.transverse⟩⟩
  · rintro ⟨P⟩
    exact ⟨⟨P.chart,P.radius,P.pos,fun x hx => P.misses x (surgery.symm ▸ hx),
      P.spanning.arc,P.spanning.embedding,P.spanning.start,P.spanning.finish,P.spanning.interior,
      (physical_band_intersection_iff P.chart P.spanning.arc).mpr P.spanning.intersection,
      P.derivative,P.regular,P.transverse⟩⟩

noncomputable def CompatibleSliceSpheres {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (first : Bool) : Prop :=
  ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) →
    Topology.IsEmbedding (C.box s ∘ chordBand (C.height s)) →
    (∀ e, Topology.IsEmbedding (C.smoothingCircle s e)) →
    bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s) =
      range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true) →
    SphereSeparated (range (C.smoothingCircle s first)) (range (C.smoothingCircle s (!first))) →
    Nonempty (PhysicalBandSphereData (C.box s) (C.height s)
      (range (C.smoothingCircle s false) ∪ range (C.smoothingCircle s true)))

theorem compatible_slice_spheres_iff {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (first : Bool) :
    CompatibleSliceSpheres C first ↔ UnknottedSliceBandSpheres C first := by
  constructor <;> intro all <;> filter_upwards [all] with s atSlice <;>
    intro unknotted band circles surgery side
  · exact (physical_sphere_iff_band_sphere surgery).mp (atSlice unknotted band circles surgery side)
  · exact (physical_sphere_iff_band_sphere surgery).mpr (atSlice unknotted band circles surgery side)

theorem ordinary_comparison_from_physical_spheres {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) (first : Bool)
    (split : SphereSeparated (range (C.smoothingCircle E.b first)) (range (C.smoothingCircle E.b (!first))))
    (geometry : CompatibleSliceSpheres C first) :
    ∃ h > 0, ∀ s ∈ Ioo (E.b-h) E.b, ∀ r ∈ Ioo E.b (E.b+h),
      s ∈ Ioo E.p E.b ∧ r ∈ Ioo E.b E.q ∧ (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family r)) :=
  ordinary_comparison_on_regular_intervals C fan first split ((compatible_slice_spheres_iff C first).mp geometry)

end
end Trefoil.OneHole.Extraction.ProofBlocks
