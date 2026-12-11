import TrexagonCompat
import Trefoil.BandDiskSphere
import Trefoil.PhysicalRailClosure
import Trefoil.IsolatedBandSphere

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
local instance : Fact (0<(3:ℝ)) := ⟨by norm_num⟩
open private nonzero_of_model from Trefoil.IsolatedBandSphere

noncomputable def MarkedCrossingChart.HasCleanDisk {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (s : ℝ) : Prop :=
  ∃ e : Bool, Nonempty (CleanBandDisk (C.box s)
    (range (C.smoothingCircle s e)) (range (C.smoothingCircle s (!e))))

theorem MarkedCrossingChart.band_sphere_from_disk_near {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) : ∀ᶠ s in 𝓝[≠] E.b, C.HasCleanDisk s →
      Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s)) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.local_tangle,C.smoothingCircles_bandSurgery,
    ((small.and C.cylinder_trace).and C.smoothingCircles_trace).filter_mono nhdsWithin_le_nhds]
    with s m surgery h
  rintro ⟨e,⟨A⟩⟩
  let O := cylinderExterior (C.box s) (E.D.family s)
  have eq := railClosure_of_cylinder_trace _ _ h.1.1 h.1.2
  have cover : bandSmoothing (C.box s ∘ chordBand (C.height s))
      (railClosure (C.box s) O (C.height s)) ⊆
      range (C.smoothingCircle s e) ∪ range (C.smoothingCircle s (!e)) := by
    rw [eq,surgery]
    cases e <;> simp [union_comm]
  rw [←eq]
  exact band_sphere_of_clean_disk _ O (fun _ hp => hp.2) (nonzero_of_model m) h.1.1 cover
    (isCompact_range (h.2.1 (!e)).1.continuous) A

end
end Trefoil.Tangle

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private nonzero_of_model from Trefoil.IsolatedBandSphere

theorem physical_crossing_of_clean_disk_on_either_side {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      C.HasCleanDisk s ∨ C.HasCleanDisk t → AmbientIsotopic (E.D.family s) (E.D.family t) := by
  obtain ⟨U,hu,replacePos⟩ := C.resolution_on_original_exterior true fan
  obtain ⟨V,hv,replaceNeg⟩ := C.resolution_on_original_exterior false fan
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have win : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.L E.R := isOpen_Ioo.mem_nhds
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  have compact := win.mono fun s hs => (show IsCompact (E.D.family s) by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self hs)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop)))
  have info := ((C.cylinder_trace.and (small.and compact)).filter_mono nhdsWithin_le_nhds).and
    (C.local_tangle.and C.band_sphere_from_disk_near)
  refine ⟨_,inter_mem hu (inter_mem hv info),?_⟩
  rintro s ⟨su,sv,⟨ts,sk,cs⟩,ms,getS⟩ sb t ⟨tu,tv,⟨tt,tk,ct⟩,mt,getT⟩ bt disk
  have neg : Relative 0 (crossingStrand (C.height s)) 0 (halfTurn false) {0,1} := by simpa [not_lt_of_ge sb.le] using! ms
  have pos : Relative 0 (crossingStrand (C.height t)) 0 (halfTurn true) {0,1} := by simpa [bt] using! mt
  rcases disk with hs|ht
  · obtain ⟨B⟩ := getS hs
    have move := crossing_on_original_exterior_of_spanning_arc (C.box s) cs B.chart
      (nonzero_of_model neg) sk tk neg pos ts B.pos B.misses B.spanning B.regular B.transverse
    exact move.trans (replacePos s su t tu _ pos pos)
  · obtain ⟨B⟩ := getT ht
    have move := crossing_on_original_exterior_from_positive (C.box t) ct B.chart
      (nonzero_of_model pos) tk sk pos neg tt B.pos B.misses B.spanning B.regular B.transverse
    exact (move.trans (replaceNeg t tv s sv _ neg neg)).symm

end
end Trefoil.OneHole.Extraction
