import TrexagonCompat
import MovingFocusRelativeBoundary
import MarkedChordEmbeddedMovie
import Trefoil.DisplacedContraction

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

structure ReturnPairGeometry where
  first : ReturnedArcData
  second : ReturnedArcData
  l₀ : ℝ
  r₀ : ℝ
  l₁ : ℝ
  r₁ : ℝ
  gap₀ : l₀ < r₀
  gap₁ : l₁ < r₁
  apart : r₀ ≤ l₁
  chart : HeightSpace ≃ₜ Space

noncomputable def ReturnPairGeometry.source (P : ReturnPairGeometry) (late : Bool) : Set Space :=
  P.chart '' (if late then range (P.second.source P.l₁ P.r₁)
    else range (P.first.source P.l₀ P.r₀))

noncomputable def ReturnPairGeometry.reference (P : ReturnPairGeometry) (late : Bool) : Set Space :=
  P.chart '' (if late then range (P.second.target P.l₁ P.r₁)
    else range (P.first.target P.l₀ P.r₀))

noncomputable def ReturnPairGeometry.fixedRegion (P : ReturnPairGeometry) : Set Space :=
  P.chart.symm ⁻¹' pairExterior P.l₀ P.r₀ P.l₁ P.r₁

theorem return_pair_spatial_motion (P : ReturnPairGeometry) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun v : Time × Space => H v.1 v.2) ∧
      Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, x∈P.fixedRegion → H t x=x) ∧
      ∀ late : Bool, ∀ E : Set Space, E ⊆ P.fixedRegion →
        H 1 '' (P.source late ∪ E) = P.reference late ∪ E := by
  obtain ⟨M,fixed,first,second⟩ := two_return_arcs_relative_motion
    P.first P.second P.gap₀ P.gap₁ P.apart
  let H (t : Time) : Space ≃ₜ Space := P.chart.symm.trans ((M.map t).trans P.chart)
  have evaluation (t : Time) (x : Space) :
      H t x = P.chart (M.map t (P.chart.symm x)) := rfl
  have continuous_forward : Continuous (fun v : Time × Space => H v.1 v.2) :=
    P.chart.continuous.comp (M.continuous_map.comp
      (continuous_fst.prodMk (P.chart.symm.continuous.comp continuous_snd)))
  have continuous_inverse : Continuous (fun v : Time × Space => (H v.1).symm v.2) :=
    P.chart.continuous.comp (M.continuous_symm.comp
      (continuous_fst.prodMk (P.chart.symm.continuous.comp continuous_snd)))
  have fixes (t : Time) (x : Space) (hx : x∈P.fixedRegion) : H t x=x := by
    rw [evaluation,fixed t (P.chart.symm x) hx,P.chart.apply_symm_apply]
  have images (S : Set HeightSpace) :
      H 1 '' (P.chart '' S) = P.chart '' (M.map 1 '' S) := by
    rw [image_image,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,evaluation,P.chart.symm_apply_apply]
  refine ⟨H,continuous_forward,continuous_inverse,?_,fixes,?_⟩
  · intro x
    rw [evaluation,M.initial,P.chart.apply_symm_apply]
  · intro late E exterior
    have arc : H 1 '' P.source late = P.reference late := by
      cases late
      · simp only [ReturnPairGeometry.source,ReturnPairGeometry.reference,
          Bool.false_eq_true,ite_false,images,first]
      · simp only [ReturnPairGeometry.source,ReturnPairGeometry.reference,
          ite_true,images,second]
    have extImage : H 1 '' E=E := by
      calc H 1 '' E = id '' E := image_congr (fun x hx => fixes 1 x (exterior hx))
           _ = E := image_id E
    rw [image_union,arc,extImage]

theorem sphereSeparated_iff_of_labelled_images
    {S T U V : Set Space} (H : Space ≃ₜ Space)
    (left : H '' S=U) (right : H '' T=V) :
    SphereSeparated S T ↔ SphereSeparated U V := by
  constructor
  · rintro ⟨G,r,rp,inside,outside⟩
    refine ⟨H.symm.trans G,r,rp,?_,?_⟩
    · rintro x hx
      obtain ⟨y,hy,rfl⟩ := left.symm ▸ hx
      simpa using! inside hy
    · rintro x hx
      obtain ⟨y,hy,rfl⟩ := right.symm ▸ hx
      simpa using! outside hy
  · rintro ⟨G,r,rp,inside,outside⟩
    exact ⟨H.trans G,r,rp,
      fun x hx => inside (left ▸ mem_image_of_mem H hx),
      fun x hx => outside (right ▸ mem_image_of_mem H hx)⟩

theorem return_pair_preserves_all_exterior_edits
    (P : ReturnPairGeometry) {J : Type*} (exterior : J → Bool → Set Space)
    (outside : ∀ j e, exterior j e ⊆ P.fixedRegion) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun v : Time × Space => H v.1 v.2) ∧
      Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, x∈P.fixedRegion → H t x=x) ∧
      (∀ j e, H 1 '' (P.source e ∪ exterior j e) =
        P.reference e ∪ exterior j e) ∧
      ∀ j,
        SphereSeparated (P.source false ∪ exterior j false)
          (P.source true ∪ exterior j true) ↔
        SphereSeparated (P.reference false ∪ exterior j false)
          (P.reference true ∪ exterior j true) := by
  obtain ⟨H,cf,ci,start,fixed,images⟩ := return_pair_spatial_motion P
  refine ⟨H,cf,ci,start,fixed,fun j e => images e _ (outside j e),?_⟩
  intro j
  exact sphereSeparated_iff_of_labelled_images (H 1)
    (images false _ (outside j false)) (images true _ (outside j true))

theorem physical_smoothing_transport_from_return_decomposition
    {K : AnalyticKnot} {E : OneHole.Event K} (C : Tangle.MarkedCrossingChart E.toCrossingWindow) :
    ∀ᶠ s in 𝓝 E.b, ∀ P : ReturnPairGeometry, ∀ exterior : Bool → Set Space,
      (∀ e, exterior e ⊆ P.fixedRegion) →
      (∀ e, C.componentTrace s e = P.source e ∪ exterior e) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun v : Time × Space => H v.1 v.2) ∧
        Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ t x, x∈P.fixedRegion → H t x=x) ∧
        (∀ e, H 1 '' range (C.smoothingCircle s e)=P.reference e ∪ exterior e) ∧
        (SphereSeparated (range (C.smoothingCircle s false))
          (range (C.smoothingCircle s true)) ↔
          SphereSeparated (P.reference false ∪ exterior false)
            (P.reference true ∪ exterior true)) := by
  filter_upwards [C.smoothingCircles_trace] with s trace
  intro P exterior outside decomposition
  obtain ⟨H,cf,ci,start,fixed,images⟩ := return_pair_spatial_motion P
  have exactImages (e : Bool) :
      H 1 '' range (C.smoothingCircle s e)=P.reference e ∪ exterior e := by
    rw [(trace.1 e).2,decomposition e]
    exact images e _ (outside e)
  exact ⟨H,cf,ci,start,fixed,exactImages,
    sphereSeparated_iff_of_labelled_images (H 1) (exactImages false) (exactImages true)⟩

end Trefoil.MovingFocus
