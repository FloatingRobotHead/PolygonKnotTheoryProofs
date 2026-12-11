import TrexagonCompat
import Trefoil.SmoothMovingPassage
import Trefoil.AnalyticRailLevel
import Trefoil.RailBandSeparator

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

theorem regularize_spanning_at_accessible_levels (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p ∈ O, p.1 ≤ 0 ∨ 1 ≤ p.1 ∨ 1 ≤ ‖p.2‖)
    {S : Set Space} {k r : ℝ} (nk : k ≠ 0) (small : |k| < 1/4)
    (recovery : railClosure D O k = S) {A : Bool → AddCircle (3:ℝ) → Space} {e : Bool}
    (surgery : bandSmoothing (D ∘ chordBand k) S=range (A false) ∪ range (A true))
    (compact : ∀ side, IsCompact (range (A side)))
    (tip : ∀ side, D ((MarkedCrossingChart.face side).val,0)∈range (A side)) (W : Space ≃ₜ Space)
    (inside : ∀ x ∈ range (A e), ‖W x‖ < r)
    (out : ∀ x ∈ range (A (!e)), r < ‖W x‖)
    (span : SpanningBandIntersection (D.trans W) k r)
    (levels : let c := (span.arc 0).1.val
      let f := fun z : ℝ => ‖W (D (z,0))‖
      c∈Ioo (0:ℝ) 1 → f c=r → ((f 0<r ∧ r<f 1) ∨ (f 1<r ∧ r<f 0)) →
      (∀ z∈Icc (0:ℝ) 1, f z=r → z=c) →
      ∀ᶠ y in 𝓝[>] c, y∈Ioo (0:ℝ) 1 ∧ deriv f y≠0 ∧ ∀ z∈Icc (0:ℝ) 1, f z=f y ↔ z=y)
    (accessible : ∃ᶠ z in 𝓝[>] (span.arc 0).1.val, ∃ L : (ℝ × ℂ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p => ‖W (D p)‖) L (z,0))
    {V : Set ℝ} (window : V ∈ 𝓝 r) :
    ∃ P : TransverseBandSphere D k S, P.radius ∈ V ∧
      EqOn P.chart W (range (A false) ∪ range (A true)) ∧
      (∀ x ∈ range (A e), ‖P.chart x‖ < P.radius) ∧
      (∀ x ∈ range (A (!e)), P.radius < ‖P.chart x‖) := by
  subst S
  let c := (span.arc 0).1
  let f (z : ℝ) := ‖W (D (z,0))‖
  have cf : Continuous f := (D.trans W).continuous.norm.comp (continuous_id.prodMk continuous_const)
  have hit (z : Time) : f z.val = r ↔ z = c := by
    simpa [f,c,boundaryRail,chordBand,mem_sphere_zero_iff_norm] using! span.rail_hits nk z false
  have root := (hit c).mpr rfl
  have order : (f 0 < r ∧ r < f 1) ∨ (f 1 < r ∧ r < f 0) := by
    have lo := inside _ (tip e)
    have hi := out _ (tip (!e))
    cases e
    · exact .inr ⟨lo,hi⟩
    · exact .inl ⟨lo,hi⟩
  have hc : c.val ∈ Ioo (0:ℝ) 1 := by
    rcases order with h | h
    · exact ⟨lt_of_le_of_ne c.property.1 (fun eq => h.1.ne (eq ▸ root)),
        lt_of_le_of_ne c.property.2 (fun eq => h.2.ne' (eq ▸ root))⟩
    · exact ⟨lt_of_le_of_ne c.property.1 (fun eq => h.2.ne' (eq ▸ root)),
        lt_of_le_of_ne c.property.2 (fun eq => h.1.ne (eq ▸ root))⟩
  obtain ⟨p,hp,maxp⟩ := (compact e).exists_isMaxOn ⟨_,tip e⟩ W.continuous.norm.continuousOn
  obtain ⟨q,hq,minq⟩ := (compact (!e)).exists_isMinOn ⟨_,tip (!e)⟩ W.continuous.norm.continuousOn
  have gap : f c.val ∈ Ioo ‖W p‖ ‖W q‖ := root ▸ ⟨inside _ hp,out _ hq⟩
  have nearGap := cf.continuousAt.eventually (isOpen_Ioo.mem_nhds gap)
  have nearWindow : ∀ᶠ z in 𝓝 c.val, f z ∈ V := cf.continuousAt.eventually (root.symm ▸ window)
  have good := levels hc root order (fun z hz eq => congrArg Subtype.val ((hit ⟨z,hz⟩).mp eq))
  obtain ⟨z,⟨L,der⟩,⟨hz,nz,only⟩,slot,inWindow⟩ :=
    (accessible.and_eventually (good.and ((nearGap.and nearWindow).filter_mono nhdsWithin_le_nhds))).exists
  have along : HasDerivAt (fun w : ℝ => (w, (0 : ℂ))) (1,0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ))
  have chain : deriv f z = L (1,0) :=
    calc
      deriv f z = deriv ((fun p : ℝ × ℂ => ‖W (D p)‖) ∘ (fun w : ℝ => (w,0))) z := rfl
      _ = _ := (der.hasFDerivAt.comp_hasDerivAt z along).deriv
  have clear (x) (hx : x ∈ bandSmoothing (D ∘ chordBand k) (railClosure D O k)) : ‖W x‖ ≠ f z := by
    rw [surgery] at hx
    have sides : x ∈ range (A e) ∨ x ∈ range (A (!e)) := by cases e <;> simp_all only [Bool.not_false, Bool.not_true, mem_union, or_comm]
    exact sides.elim (fun h => ((maxp h).trans_lt slot.1).ne) (fun h => (slot.2.trans_le (minq h)).ne')
  obtain ⟨P,rad,same,_⟩ := band_sphere_of_single_rail D O outside nk small hz W
    ((norm_nonneg _).trans_lt slot.1) clear (fun w => only w.val w.property) der (chain ▸ nz)
  rw [surgery] at same
  have sub (side : Bool) : range (A side) ⊆ range (A false) ∪ range (A true) := by
    cases side
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨P,rad ▸ inWindow,same,?_,?_⟩
  · intro x hx
    rw [same (sub e hx),rad]
    exact (maxp hx).trans_lt slot.1
  · intro x hx
    rw [same (sub (!e) hx),rad]
    exact slot.2.trans_le (minq hx)

theorem regularize_spanning_sphere (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p ∈ O, p.1 ≤ 0 ∨ 1 ≤ p.1 ∨ 1 ≤ ‖p.2‖)
    {S : Set Space} {k r : ℝ} (nk : k ≠ 0) (small : |k| < 1/4)
    (recovery : railClosure D O k = S) {A : Bool → AddCircle (3:ℝ) → Space} {e : Bool}
    (band : StandardBandSum S (D ∘ chordBand k) A e) (W : Space ≃ₜ Space)
    (inside : ∀ x ∈ range (A e), ‖W x‖ < r)
    (out : ∀ x ∈ range (A (!e)), r < ‖W x‖)
    (span : SpanningBandIntersection (D.trans W) k r)
    (analytic : AnalyticAt ℝ (fun z : ℝ => ‖W (D (z,0))‖) (span.arc 0).1.val)
    (smooth : ContDiffAt ℝ 1 (fun p => ‖W (D p)‖) ((span.arc 0).1.val,0))
    {V : Set ℝ} (window : V ∈ 𝓝 r) :
    ∃ P : TransverseBandSphere D k S, P.radius ∈ V ∧
      EqOn P.chart W (range (A false) ∪ range (A true)) ∧
      (∀ x ∈ range (A e), ‖P.chart x‖ < P.radius) ∧
      (∀ x ∈ range (A (!e)), P.radius < ‖P.chart x‖) := by
  apply regularize_spanning_at_accessible_levels D O outside nk small recovery band.forward_surgery
    (fun side => isCompact_range (band.circles_embedded side).continuous)
    (fun side => by simpa [chordBand] using! (band.short_sides side (MarkedCrossingChart.face side,0)).mpr rfl)
    W inside out span _ _ window
  · dsimp only
    intro hc root order only
    exact regular_unique_levels_on_right ((D.trans W).continuous.norm.comp (continuous_id.prodMk continuous_const))
      hc root analytic order only
  · have nearSmooth : ∀ᶠ z in 𝓝 (span.arc 0).1.val, ContDiffAt ℝ 1 (fun p => ‖W (D p)‖) (z,0) :=
      (continuous_id.prodMk (continuous_const (y := (0 : ℂ)))).continuousAt.eventually
        (smooth.eventually (by norm_num))
    exact ((nearSmooth.filter_mono nhdsWithin_le_nhds).mono
      (fun _ h => ⟨_,h.hasStrictFDerivAt_fderiv (by norm_num)⟩)).frequently

open private nonzero_of_model from Trefoil.IsolatedBandSphere

theorem compatible_spheres_of_analytic_spanning {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (g : C.SmoothGeometry) (e : Bool)
    (spanning : ∀ᶠ s in 𝓝[≠] E.b, StandardBandSum (E.D.family s)
      (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) e →
      ∃ (W : Space ≃ₜ Space) (r : ℝ),
        (∀ x ∈ range (C.smoothingCircle s e), ‖W x‖ < r) ∧
        (∀ x ∈ range (C.smoothingCircle s (!e)), r < ‖W x‖) ∧
        ∃ span : SpanningBandIntersection ((C.box s).trans W) (C.height s) r,
          AnalyticAt ℝ (fun z : ℝ => ‖W (C.box s (z,0))‖) (span.arc 0).1.val ∧
          ContDiffAt ℝ 1 (fun p => ‖W (C.box s p)‖) ((span.arc 0).1.val,0)) :
    CompatibleSliceSpheres C e := by
  apply compatible_spheres_of_standard_sums C g e
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s| < 1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b| < 1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [spanning,C.local_tangle,(small.and C.original_exterior_near).filter_mono nhdsWithin_le_nhds]
    with s build model conditions
  intro band
  obtain ⟨W,r,inside,out,span,analytic,smooth⟩ := build band
  obtain ⟨P,_⟩ := regularize_spanning_sphere (C.box s) (cylinderExterior (C.box s) (E.D.family s))
    (fun _ hp => hp.2) (nonzero_of_model model) conditions.1 conditions.2.2.1 band W inside out
    span analytic smooth (univ_mem (f := 𝓝 r))
  exact (physical_sphere_iff_band_sphere band.forward_surgery).mpr ⟨P⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
