import FiniteBatch
import RealizedLongCurve
namespace KnotRemanence.Oriented.Progress
open Set Topology
open scoped ContDiff
noncomputable section

/-- Data to be supplied by rounding the particular cut of an individual
regular polygon. The smooth representative has the entire original diagram. -/
structure SmoothRepresentative (T : DeletionTest) where
  f : ℝ → PullSpace
  smooth : ContDiff ℝ ∞ f
  regular : ∀ t, deriv (pullProjection ∘ f) t ≠ 0
  diagram : RealizesLongDiagram f T.diagram
  closure : ClosesTo f T.curve

/-- The orientation and numbering obligations are discharged for the actual
cut. Pointwise ambient smoothing of a selected cut suffices for the rest. -/
theorem representative_of_cut_rounding (T : DeletionTest)
    (round : ∀ (a : T.D.Retained T.x) (cut : PolygonLongCut
      ((numberedPolygon (by have := T.hn; omega) (T.p T.t)).delete T.D T.rotation (by simpa using T.hn) T.x)
      a T.N T.j), RealizesLongDiagram (cut.arc.long cut.coneBound) T.diagram →
      ∃ f : ℝ → PullSpace, AmbientRelated (cut.arc.long cut.coneBound) f ∧
        ContDiff ℝ ∞ f ∧ (∀ t, deriv (pullProjection ∘ f) t ≠ 0) ∧ RealizesLongDiagram f T.diagram) :
    Nonempty (SmoothRepresentative T) := by
  obtain ⟨a,cut,rep⟩ := T.regular.realizes_long_diagram T.D T.hn T.rotation T.p T.continuous
    T.N T.j T.nonzero T.t T.general T.x T.diagram T.represents
  obtain ⟨f,motion,smooth,regular,diagram⟩ := round a cut rep
  exact ⟨⟨f,smooth,regular,diagram,
    (deletion_cut_closes T.hn T.D T.rotation (T.p T.t) T.x a T.N T.j T.nonzero cut).of_long_motion motion⟩⟩

noncomputable local instance (T : DeletionTest) : Fintype (DeletionGaussLabel T.D) := Fintype.ofFinite _

/-- Exact endpoint through smooth cuts. A finite batch can choose its own
weights. Compatibility of the chosen long evaluation with the oriented
closed knot is required only on the smooth representatives used here. -/
theorem manuscript_of_smooth_polygon_batches {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (round : ∀ T, Nonempty (SmoothRepresentative T))
    (input : 1 ≤ d → Invariant v → HasOrder (system d) v →
      ∃ value : (ℝ → PullSpace) → G,
        (∀ T (M : SmoothRepresentative T), value M.f = extended (fun K => v K - v unknot) T.curve) ∧
        ∀ (batch : Finset DeletionTest) (models : ∀ T ∈ batch, SmoothRepresentative T),
          ∃ w : ArrowShape → G, ∀ T (h : T ∈ batch), value (models T h).f = shapeValue w d T.diagram) :
    Manuscript4d d v := by
  apply manuscript_of_finite_batches
  intro hd hv ft batch
  obtain ⟨value,close,fit⟩ := input hd hv ft
  let models := fun (T : DeletionTest) (_ : T ∈ batch) => Classical.choice (round T)
  obtain ⟨w,hw⟩ := fit batch models
  exact ⟨w,fun T ht => (close T (models T ht)).symm.trans (hw T ht)⟩

#print axioms representative_of_cut_rounding
#print axioms manuscript_of_smooth_polygon_batches
end
end KnotRemanence.Oriented.Progress
