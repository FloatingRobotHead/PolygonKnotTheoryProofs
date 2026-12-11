import TrexagonCompat
import Trefoil.UnknotDiskAvoidance
import Trefoil.SplitBandTail
import ActualBandNarrowing

namespace Trefoil.Tangle
open Set Filter
open scoped Topology
noncomputable section
local instance : Fact (0<(3:ℝ)) := ⟨by norm_num⟩
open private nonzero_of_model from Trefoil.IsolatedBandSphere
open private physicalBand_trace from ActualBandNarrowing

noncomputable def bandStrip (D : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (a b : Time) : Set Space :=
  (D ∘ chordBand k) '' (univ ×ˢ Icc a b)

private theorem flat_band_strip_convex (a b : Time) :
    Convex ℝ (flatBand '' (univ ×ˢ Icc a b)) := by
  rintro _ ⟨⟨z,u⟩,⟨_,hu⟩,rfl⟩ _ ⟨⟨w,v⟩,⟨_,hv⟩,rfl⟩ c d hc hd sum
  have mix {x y l r : ℝ} (hx : x∈Icc l r) (hy : y∈Icc l r) :
      c*x+d*y∈Icc l r := convex_Icc l r hx hy hc hd sum
  let Z : Time := ⟨_,mix z.property w.property⟩
  let W : Time := ⟨_,mix u.property v.property⟩
  have inside : c*u.val+d*v.val∈Icc a.val b.val := mix hu hv
  refine ⟨(Z,W),⟨mem_univ _,inside⟩,?_⟩
  ext i; fin_cases i
  · rfl
  · rfl
  · change (0:ℝ)=c*0+d*0; ring

theorem MarkedCrossingChart.resolution_disk_avoids_band_strip {K : AnalyticKnot}
    {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) → ∀ a b : Time, 0<a → b<1 →
      ∃ F : Space ≃ₜ Space, F '' E.D.family s=roundCircle ∧
        Disjoint (F ⁻¹' equatorialDisk) (bandStrip (C.box s) (C.height s) a b) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have win : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.L E.R := isOpen_Ioo.mem_nhds
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  filter_upwards [C.local_tangle,(C.cylinder_trace.and (small.and win)).filter_mono nhdsWithin_le_nhds]
    with s model info
  intro unk a b ha hb
  have nz := nonzero_of_model model
  have rails := physicalBand_trace nz info.2.1 info.1
  have sc : IsCompact (E.D.family s) := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self info.2.2)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
  have bc : IsCompact (bandStrip (C.box s) (C.height s) a b) := by
    have intervals : IsCompact (Icc a b) :=
      (isClosed_Icc.preimage (continuous_subtype_val : Continuous (Subtype.val : Time → ℝ))).isCompact
    apply (isCompact_univ.prod intervals).image
    unfold chordBand; fun_prop
  apply unknot_disk_avoids_charted_convex unk sc bc _ (physicalBandFlatten (C.box s) (C.height s) nz)
  · unfold bandStrip
    rw [physicalBandFlatten_image]
    exact flat_band_strip_convex a b
  · apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ hit
    rcases (rails p).mp hit with lo|hi
    · exact (not_le_of_gt ha) (lo ▸ hp.2.1)
    · exact (not_le_of_gt hb) (hi ▸ hp.2.2)

theorem MarkedCrossingChart.split_unknot_band_avoidance {K : AnalyticKnot}
    {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, SphereSeparated (range (C.smoothingCircle s true)) (range (C.smoothingCircle s false)) →
      IsUnknot (E.D.family s) →
      (∀ z∈Ioo (0:ℝ) 1, SphereSeparated (range (C.smoothingCircle s true))
        (range (C.smoothingCircle s false) ∪ bandTail (C.box s) (C.height s) z)) ∧
      (∀ a b : Time, 0<a → b<1 → ∃ F : Space ≃ₜ Space, F '' E.D.family s=roundCircle ∧
        Disjoint (F ⁻¹' equatorialDisk) (bandStrip (C.box s) (C.height s) a b)) := by
  filter_upwards [C.splitting_sphere_avoids_band_tail,C.resolution_disk_avoids_band_strip] with s sep disk
  exact fun split unk => ⟨sep split,disk unk⟩

end
end Trefoil.Tangle
