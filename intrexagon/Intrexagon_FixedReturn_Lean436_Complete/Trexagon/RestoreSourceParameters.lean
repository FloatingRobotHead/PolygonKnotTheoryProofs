import TrexagonCompat
import GoodPlaneExtraction
import Trefoil.SimultaneousCuts

namespace Trefoil.OneHole
open Set Metric

theorem source_parameters_near_of_curves_near (K : AnalyticKnot) {a t : ℝ}
    (span : t < a + 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ x ∈ Icc a t, ∀ i ∈ Icc a t,
      dist (K.curve x) (K.curve i) < ε → dist x i < δ := by
  let far := (Icc a t ×ˢ Icc a t) ∩ {q : ℝ × ℝ | δ ≤ dist q.1 q.2}
  have compact : IsCompact far :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let gap (q : ℝ × ℝ) := dist (K.curve q.1) (K.curve q.2)
  have c := (K.analytic.contDiff (n := 1)).continuous
  have cg : Continuous gap := (c.comp continuous_fst).dist (c.comp continuous_snd)
  by_cases h : far.Nonempty
  · obtain ⟨q,hq,best⟩ := compact.exists_isMinOn h cg.continuousOn
    obtain ⟨⟨hx,hi⟩,sep⟩ := hq
    change δ ≤ dist q.1 q.2 at sep
    have dq : q.1 ≠ q.2 := by
      intro eq
      exact (not_lt_of_ge sep) (by simp [eq,hd])
    have pos : 0 < gap q := by
      apply dist_pos.mpr
      rcases lt_or_gt_of_ne dq with lt | gt
      · exact (Extraction.curve_distinct_short K lt (by linarith [hi.2,hx.1])).symm
      · exact Extraction.curve_distinct_short K gt (by linarith [hx.2,hi.1])
    refine ⟨gap q,pos,?_⟩
    intro x hx i hi near
    apply lt_of_not_ge
    intro hfar
    exact (not_lt_of_ge (best (show (x,i) ∈ far from ⟨⟨hx,hi⟩,hfar⟩))) near
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx i hi _
    apply lt_of_not_ge
    intro hfar
    exact h ⟨(x,i),⟨hx,hi⟩,hfar⟩

theorem source_parameter_near_of_curve_near (K : AnalyticKnot) {a t i : ℝ}
    (span : t < a + 1) (hi : i ∈ Icc a t) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ x ∈ Icc a t, dist (K.curve x) (K.curve i) < ε → dist x i < δ := by
  obtain ⟨ε,hε,near⟩ := source_parameters_near_of_curves_near K span hd
  exact ⟨ε,hε,fun x hx => near x hx i hi⟩

theorem localized_cut_parameters_near (K : AnalyticKnot) {a t : ℝ}
    (span : t < a + 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ {L R : ℝ} (D : ResolvedSweep K a L R), L ≤ t →
      (∀ i, D.room i ⊆ ball (K.curve i) ε) →
      ∀ i ∈ D.sites, ∀ x ∈ Icc (D.cut i).1 (D.cut i).2, dist x i < δ := by
  obtain ⟨ε,ep,near⟩ := source_parameters_near_of_curves_near K span hd
  refine ⟨ε,ep,?_⟩
  intro L R D lim room i hi x hx
  obtain ⟨al,li,ir,rb⟩ := D.order i hi
  exact near x ⟨al.le.trans hx.1,hx.2.trans (rb.le.trans lim)⟩
    i ⟨(al.trans li).le,(ir.trans rb).le.trans lim⟩
    (room i (D.localArc i hi ⟨x,hx,rfl⟩))

end Trefoil.OneHole
