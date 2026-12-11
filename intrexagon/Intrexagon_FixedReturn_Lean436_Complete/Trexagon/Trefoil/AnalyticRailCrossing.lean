import TrexagonCompat
import Trefoil.AnalyticRailLevel
import Trefoil.PhysicalCrossingConvexHulls

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

theorem crossing_of_one_analytic_rail_hit {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (A : (ℝ × ℂ) ≃ₜ Space) {r c : ℝ} (e : Bool)
    (inside : ∀ x ∈ C.componentTrace E.b e, ‖A ((C.box E.b).symm x)‖ < r)
    (outside : ∀ x ∈ C.componentTrace E.b (!e), r < ‖A ((C.box E.b).symm x)‖)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (unique : ∀ z : Time, ‖A (z.val, 0)‖ = r ↔ z.val = c)
    (analytic : AnalyticAt ℝ (fun z : ℝ => ‖A (z, 0)‖) c)
    (smooth : ContDiffAt ℝ 1 (fun p => ‖A p‖) (c, 0)) :
    ∃ U ∈ 𝓝[≠] E.b, ∀ s ∈ U, s < E.b → ∀ t ∈ U, E.b < t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  let f (z : ℝ) := ‖A (z, 0)‖
  let g (x : Space) := ‖A ((C.box E.b).symm x)‖
  have cf : Continuous f := A.continuous.norm.comp (continuous_id.prodMk continuous_const)
  have cg : Continuous g := A.continuous.norm.comp (C.box E.b).symm.continuous
  have root : f c = r := (unique ⟨c, Ioo_subset_Icc_self hc⟩).mpr rfl
  have tip (side : Bool) : C.box E.b ((MarkedCrossingChart.face side).val, 0) ∈
      C.componentTrace E.b side := .inr ⟨0, by simp [MarkedCrossingChart.endCap]⟩
  have low := inside _ (tip e)
  have high := outside _ (tip (!e))
  simp only [Homeomorph.symm_apply_apply] at low high
  have order : (f 0 < r ∧ r < f 1) ∨ (f 1 < r ∧ r < f 0) := by
    cases e
    · exact .inr ⟨low, high⟩
    · exact .inl ⟨low, high⟩
  have traces := C.smoothingCircles_trace.self_of_nhds.1
  have compact (side : Bool) : IsCompact (C.componentTrace E.b side) :=
    (traces side).2 ▸ isCompact_range (traces side).1.continuous
  obtain ⟨p, hp, maxp⟩ := (compact e).exists_isMaxOn ⟨_, tip e⟩ cg.continuousOn
  obtain ⟨q, hq, minq⟩ := (compact (!e)).exists_isMinOn ⟨_, tip (!e)⟩ cg.continuousOn
  have gap : f c ∈ Ioo (g p) (g q) := root ▸ ⟨inside p hp, outside q hq⟩
  have nearGap : ∀ᶠ z in 𝓝 c, f z ∈ Ioo (g p) (g q) :=
    cf.continuousAt.eventually (isOpen_Ioo.mem_nhds gap)
  have nearSmooth : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ 1 (fun p => ‖A p‖) (z, 0) :=
    (continuous_id.prodMk (continuous_const (y := (0 : ℂ)))).continuousAt.eventually
      (smooth.eventually (by norm_num))
  have levels := regular_unique_levels_on_right cf hc root analytic order
    (fun z hz => (unique ⟨z, hz⟩).mp)
  obtain ⟨z, ⟨hz, nz, only⟩, slot, differentiable⟩ :=
    (levels.and ((nearGap.and nearSmooth).filter_mono nhdsWithin_le_nhds)).exists
  have D := differentiable.hasStrictFDerivAt_fderiv (by norm_num)
  have along : HasDerivAt (fun s : ℝ => (s, (0 : ℂ))) (1,0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ))
  have chain : deriv f z = (fderiv ℝ (fun p => ‖A p‖) (z, 0)) (1, 0) :=
    calc
      deriv f z = deriv ((fun p : ℝ × ℂ => ‖A p‖) ∘ (fun s : ℝ => (s, (0 : ℂ)))) z := rfl
      _ = _ := (D.hasFDerivAt.comp_hasDerivAt z along).deriv
  exact crossing_of_central_rail_sphere C fan A ((norm_nonneg _).trans_lt slot.1) e
    (fun x hx => (maxp hx).trans_lt slot.1) (fun x hx => slot.2.trans_le (minq hx)) hz
    (fun u => only u.val u.property) D (chain ▸ nz)

theorem Event.two_hits_of_analytic_separator {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (A : (ℝ × ℂ) ≃ₜ Space) {r : ℝ} (e : Bool)
    (inside : ∀ x ∈ C.componentTrace E.b e, ‖A ((C.box E.b).symm x)‖ < r)
    (outside : ∀ x ∈ C.componentTrace E.b (!e), r < ‖A ((C.box E.b).symm x)‖)
    (regularity : ∀ z ∈ Ioo (0 : ℝ) 1, ‖A (z, 0)‖ = r →
      AnalyticAt ℝ (fun u : ℝ => ‖A (u, 0)‖) z ∧ ContDiffAt ℝ 1 (fun p => ‖A p‖) (z, 0)) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      u < v ∧ ‖A (u, 0)‖ = r ∧ ‖A (v, 0)‖ = r := by
  let f (z : ℝ) := ‖A (z, 0)‖
  have cf : Continuous f := A.continuous.norm.comp (continuous_id.prodMk continuous_const)
  have tip (side : Bool) : C.box E.b ((MarkedCrossingChart.face side).val, 0) ∈
      C.componentTrace E.b side := .inr ⟨0, by simp [MarkedCrossingChart.endCap]⟩
  have low := inside _ (tip e)
  have high := outside _ (tip (!e))
  simp only [Homeomorph.symm_apply_apply] at low high
  have order : (f 0 < r ∧ r < f 1) ∨ (f 1 < r ∧ r < f 0) := by
    cases e
    · exact .inr ⟨low, high⟩
    · exact .inl ⟨low, high⟩
  have interior {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hit : f z = r) : z ∈ Ioo (0 : ℝ) 1 := by
    have ends : f 0 ≠ r ∧ f 1 ≠ r := order.elim (fun h => ⟨h.1.ne, h.2.ne'⟩) (fun h => ⟨h.2.ne', h.1.ne⟩)
    exact ⟨lt_of_le_of_ne hz.1 (fun eq => ends.1 (eq ▸ hit)),
      lt_of_le_of_ne hz.2 (fun eq => ends.2 (eq ▸ hit))⟩
  obtain ⟨c, hc, hit⟩ : r ∈ f '' Icc (0 : ℝ) 1 := order.elim
    (fun h => intermediate_value_Icc zero_le_one cf.continuousOn ⟨h.1.le, h.2.le⟩)
    (fun h => intermediate_value_Icc' zero_le_one cf.continuousOn ⟨h.1.le, h.2.le⟩)
  have ci := interior hc hit
  by_contra noPair
  have unique (z : Time) : f z.val = r ↔ z.val = c := by
    refine ⟨fun hz => ?_, fun eq => eq ▸ hit⟩
    rcases lt_trichotomy z.val c with l | eq | g
    · exact (noPair ⟨z.val, interior z.property hz, c, ci, l, hz, hit⟩).elim
    · exact eq
    · exact (noPair ⟨c, ci, z.val, interior z.property hz, g, hit, hz⟩).elim
  have h := regularity c ci hit
  exact Event.no_crossing_isotopy E (crossing_of_one_analytic_rail_hit C fan A e inside outside ci unique h.1 h.2)

end
end Trefoil.OneHole.Extraction
