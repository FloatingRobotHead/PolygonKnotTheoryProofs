import TrexagonCompat
import Trefoil.PhysicalBandStripDisk
import Trefoil.AdverseDiskSphere

namespace Trefoil.FocusCases
open Set Metric Filter Cone OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
noncomputable section

theorem FocalInteriorGeometry.selected_focus_band_avoidance
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    (selected : Chunk9.Selected K a t c) {ρ : ℝ} (pos : 0<ρ) :
    ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E ∧ C.i=c ∧ ∀ᶠ s in 𝓝[<] E.b,
      IsUnknot (E.D.family s) ∧
      (∀ z∈Ioo (0:ℝ) 1, SphereSeparated (range (C.smoothingCircle s true))
        (range (C.smoothingCircle s false) ∪ bandTail (C.box s) (C.height s) z)) ∧
      (∀ a b : Time, 0<a → b<1 → ∃ F : Space ≃ₜ Space, F '' E.D.family s=roundCircle ∧
        Disjoint (F ⁻¹' equatorialDisk) (bandStrip (C.box s) (C.height s) a b)) := by
  obtain ⟨E,C,loc,ci,Q,r,rp,ins,out⟩ := D.selected_focus_has_split_smoothing knotted noHex selected ρ pos
  refine ⟨E,C,loc,ci,?_⟩
  have left : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds E.times.2.2.1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have near := C.split_unknot_band_avoidance.filter_mono
    (nhdsWithin_mono _ (show Iio E.b⊆{E.b}ᶜ from fun _ h => ne_of_lt h))
  have labels := (C.fixed_sphere_near_event_label true Q r ins out).and C.smoothingCircles_trace
  filter_upwards [left,near,labels.filter_mono nhdsWithin_le_nhds] with s hs avoid data
  have unk := E.before s hs
  exact ⟨unk,avoid ⟨Q,r,rp,by simpa only [(data.2.1 true).2] using! data.1.1,
    by simpa only [(data.2.1 false).2] using! data.1.2.1⟩ unk⟩

end
end Trefoil.FocusCases
