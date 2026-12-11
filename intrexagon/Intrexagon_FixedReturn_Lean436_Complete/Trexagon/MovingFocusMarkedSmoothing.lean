import TrexagonCompat
import MovingFocusPhysicalTransport
import MarkedFocusExteriorLabels

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

theorem marked_smoothing_of_local_cap_geometry
    {K : AnalyticKnot} {E : OneHole.Event K} (C : Tangle.MarkedCrossingChart E.toCrossingWindow) :
    ∀ᶠ s in 𝓝 E.b, ∀ᶠ t in 𝓝 E.b,
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun v : Time × Space => H v.1 v.2) ∧
        Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ u x, x∈Tangle.spectatorEdges E.D C.i → H u x=x) ∧
        (∀ e, H 1 '' C.smoothingExterior s e=C.smoothingExterior t e) ∧
        ∀ P : ReturnPairGeometry,
          (∀ e, P.source e=H 1 '' range (C.endCap s (Tangle.MarkedCrossingChart.face e))) →
          (∀ e, P.reference e=range (C.endCap t (Tangle.MarkedCrossingChart.face e))) →
          (∀ e, C.smoothingExterior t e ⊆ P.fixedRegion) →
          ∃ J : Time → Space ≃ₜ Space,
            Continuous (fun v : Time × Space => J v.1 v.2) ∧
            Continuous (fun v : Time × Space => (J v.1).symm v.2) ∧
            (∀ x, J 0 x=x) ∧
            (∀ x, H 1 x∈P.fixedRegion → J 1 x=H 1 x) ∧
            (∀ e, J 1 '' range (C.smoothingCircle s e)=range (C.smoothingCircle t e)) ∧
            (SphereSeparated (range (C.smoothingCircle s false))
              (range (C.smoothingCircle s true)) ↔
              SphereSeparated (range (C.smoothingCircle t false))
                (range (C.smoothingCircle t true))) := by
  filter_upwards [C.labeled_smoothing_exterior,C.smoothingCircles_trace] with s exterior traceS
  filter_upwards [exterior,C.smoothingCircles_trace] with t data traceT
  obtain ⟨H,cf,ci,start,fixed,_,_,exts,_⟩ := data
  refine ⟨H,cf,ci,start,fixed,exts,?_⟩
  intro P capSource capTarget clear
  obtain ⟨M,mf,mi,mstart,mfixed,images⟩ := return_pair_spatial_motion P
  let J (u : Time) := (H u).trans (M u)
  have full (e : Bool) : J 1 '' range (C.smoothingCircle s e)=
      range (C.smoothingCircle t e) := by
    have first : H 1 '' range (C.smoothingCircle s e)=
        P.source e ∪ C.smoothingExterior t e := by
      rw [(traceS.1 e).2]
      change H 1 '' (C.smoothingExterior s e ∪ range (C.endCap s _)) = _
      rw [image_union,exts e,←capSource e,union_comm]
    change ((M 1) ∘ (H 1)) '' _ = _
    rw [image_comp,first,images e _ (clear e),capTarget e,(traceT.1 e).2]
    change range (C.endCap t _) ∪ C.smoothingExterior t e =
      C.smoothingExterior t e ∪ range (C.endCap t _)
    exact union_comm _ _
  refine ⟨J,mf.comp (continuous_fst.prodMk cf),
    ci.comp (continuous_fst.prodMk mi),?_,?_,full,?_⟩
  · intro x
    change M 0 (H 0 x)=x
    rw [start,mstart]
  · intro x hx
    exact mfixed 1 (H 1 x) hx
  · exact sphereSeparated_iff_of_labelled_images (J 1) (full false) (full true)

end Trefoil.MovingFocus
