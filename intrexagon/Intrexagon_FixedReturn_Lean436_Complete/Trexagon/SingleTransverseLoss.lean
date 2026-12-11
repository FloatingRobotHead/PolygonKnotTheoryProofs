import TrexagonCompat
import ActualUpperRailSphere
import SingleContactPhysicalSphereComplete
import SmoothMarkedChordEvent
import Trefoil.ClassifiedLoss

namespace Trefoil.OneHole.Extraction

open Set Filter Metric Tangle
open scoped Topology
noncomputable section

theorem Event.false_of_upper_rail_spheres {K : AnalyticKnot} (E : OneHole.Event K)
    (C : MarkedCrossingChart E.toCrossingWindow)
    (fan : Slide.SourceFan K E.a E.b)
    (spheres : ∀ᶠ s in 𝓝[≠] E.b,
      Nonempty (TransverseUpperRailSphere (C.box s) (C.height s) (E.D.family s))) :
    False := by
  have left : 𝓝[<] E.b ≤ 𝓝[≠] E.b :=
    nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have low : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds E.times.2.2.1).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  have high : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds E.times.2.2.2.1).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,⟨sphere,compare⟩,hs⟩ :=
    (((spheres.filter_mono left).and
      (physical_crossing_of_upper_rail_sphere C fan)).and low).exists
  obtain ⟨u,iso,hu⟩ := (compare.and high).exists
  exact E.after u hu ((iso sphere.some).symm.trans (E.before s hs))

theorem single_transverse_excludes_loss (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (noHexagon : ¬HasTrefoilHexagon K) : ExcludesLoss K a t i := by
  obtain ⟨δ,dp,spheres⟩ := localized_single_physical_sphere K span site single
    exposed active moving noHexagon
  refine ⟨δ,dp,?_⟩
  intro E loc
  have anchor : E.a=a := loc.anchor
  have eventExposed : Exposed K E.a := anchor.symm ▸ exposed
  obtain ⟨fan⟩ := exposed_event_source_fan E eventExposed
  obtain ⟨C,geometry⟩ := marked_crossing_chart_smooth_geometry E fan
  let L : Space ≃L[ℝ] Space := ContinuousLinearEquiv.refl ℝ Space
  obtain ⟨H,r,c,ε,rp,cp,ep,first,second,one,patch,radius⟩ :=
    spheres E loc C geometry L
  have family := C.sphere_family_for_actual_upper_rails geometry (fun _ => L)
    (L.continuous.comp continuous_snd) (L.symm.continuous.comp continuous_snd)
    H rp cp.1 ep first second one patch radius
  exact Trefoil.OneHole.Extraction.Event.false_of_upper_rail_spheres E C fan family

theorem single_transverse_loss_has_hexagon (K : AnalyticKnot) {a t i : ℝ}
    (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (loss : LossAtAllScales K a t i) : HasTrefoilHexagon K := by
  classical
  by_contra noHexagon
  obtain ⟨E,loc⟩ := loss 1 one_pos
  have anchor : E.a=a := loc.anchor
  have span : t<a+1 := by
    rw [←anchor]
    exact loc.bracket.2.2.1.trans E.times.2.2.2.2.2
  obtain ⟨δ,dp,none⟩ := single_transverse_excludes_loss K span site single
    exposed active moving noHexagon
  obtain ⟨F,atScale⟩ := loss δ dp
  exact none F atScale

end
end Trefoil.OneHole.Extraction
