import TrexagonCompat
import PhysicalUpperRailClosure
import Trefoil.IsolatedBandSphere

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

structure TransverseUpperRailSphere (D : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (S : Set Space) where
  chart : Space ≃ₜ Space
  radius : ℝ
  pos : 0<radius
  point : ℝ
  interior : point∈Ioo (0:ℝ) 1
  misses : ∀ x∈bandSmoothing (D ∘ chordBand k) S, ‖chart x‖≠radius
  unique : ∀ z : Time, ‖chart (D (bandUpperCoordinates k (z.val,0)))‖=radius ↔ z.val=point
  derivative : (ℝ × ℂ) →L[ℝ] ℝ
  regular : HasStrictFDerivAt (fun p => ‖chart (D (bandUpperCoordinates k p))‖) derivative (point,0)
  transverse : derivative (1,0)≠0

end
end Trefoil.Tangle

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private nonzero_of_model from Trefoil.IsolatedBandSphere

theorem physical_crossing_of_upper_rail_sphere {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) :
    ∀ᶠ s in 𝓝[<] E.b, ∀ᶠ t in 𝓝[>] E.b,
      TransverseUpperRailSphere (C.box s) (C.height s) (E.D.family s) →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  have left : 𝓝[<] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have right : 𝓝[>] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have win : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.L E.R := isOpen_Ioo.mem_nhds
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  obtain ⟨U,mem,common⟩ := C.resolution_on_original_exterior true fan
  filter_upwards [left mem,C.local_tangle.filter_mono left,
    (C.cylinder_trace.and (small.and win)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s inU model ds sb
  have neg : Relative 0 (crossingStrand (C.height s)) 0 (halfTurn false) {0,1} := by
    simpa only [show decide (E.b<s)=false from decide_eq_false (not_lt_of_ge (le_of_lt sb))] using! model
  filter_upwards [right mem,C.local_tangle.filter_mono right,
    small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t inV modelT st bt
  intro sphere
  have pos : Relative 0 (crossingStrand (C.height t)) 0 (halfTurn true) {0,1} := by
    simpa only [show decide (E.b<t)=true from decide_eq_true bt] using! modelT
  have cs : IsCompact (E.D.family s) := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self ds.2.2)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
  have twist := crossing_on_original_exterior_of_upper_rail (C.box s) cs sphere.chart
    (nonzero_of_model neg) ds.2.1 st neg pos ds.1 sphere.pos sphere.interior sphere.misses sphere.unique sphere.regular sphere.transverse
  exact twist.trans (common s inU t inV _ pos pos)

end
end Trefoil.OneHole.Extraction
