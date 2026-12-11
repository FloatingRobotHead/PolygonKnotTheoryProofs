import Intrexagon.FixedReturn.PreparationStatus

/-!
# Converting spatial localization into a source-parameter budget

The prepared private rooms shrink in ambient space.  The ordered fixed-return
argument instead prescribes a source-parameter budget before choosing its
cuts.  Compactness and injectivity on one original period connect these two
requirements, uniformly over the finite physical contact set.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section

/-- On a compact original arc shorter than one period, sufficiently small
spatial distance from a fixed source point forces a prescribed source
distance.  The radius is obtained by separating the point from the compact
image of the source parameters outside that distance. -/
theorem source_close_of_curve_close (K : AnalyticKnot) {a b u η : ℝ}
    (short : b<a+1) (inside : u∈Icc a b) (positive : 0<η) :
    ∃ δ>0, ∀ s∈Icc a b, dist (K.curve s) (K.curve u)<δ → |s-u|<η := by
  let farSource := Icc a b ∩ {s:ℝ | η≤|s-u|}
  have compactSource : IsCompact farSource := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  have compactFar : IsCompact (K.curve '' farSource) :=
    compactSource.image K.analytic.continuous
  have avoids : K.curve u∉K.curve '' farSource := by
    rintro ⟨s,hs,equal⟩
    have different : s≠u := by
      intro same
      subst s
      have no : η≤0 := by simpa using hs.2
      exact (not_le_of_gt positive) no
    rcases lt_or_gt_of_ne different with before|after
    · exact (curve_distinct_short K before (by linarith [inside.2,hs.1.1])) equal.symm
    · exact (curve_distinct_short K after (by linarith [inside.1,hs.1.2])) equal
  obtain ⟨δ,positiveδ,near⟩ := Metric.mem_nhds_iff.mp
    (compactFar.isClosed.isOpen_compl.mem_nhds avoids)
  refine ⟨δ,positiveδ,?_⟩
  intro s hs close
  by_contra notClose
  exact near close ⟨s,⟨hs,le_of_not_gt notClose⟩,rfl⟩

/-- One ambient radius works for every point in a fixed finite source set.
It is selected before the later cut endpoints. -/
theorem finite_source_close_of_curve_close (K : AnalyticKnot) {a b η : ℝ}
    (short : b<a+1) {S : Set ℝ} (finite : S.Finite)
    (inside : S⊆Icc a b) (positive : 0<η) :
    ∃ δ>0, ∀u∈S, ∀s∈Icc a b,
      dist (K.curve s) (K.curve u)<δ → |s-u|<η := by
  classical
  letI : Fintype S := finite.fintype
  choose radius positiveRadius control using fun u:S =>
    source_close_of_curve_close K short (inside u.property) positive
  have allSmall : ∀ᶠ δ:ℝ in 𝓝[>] 0, ∀u:S, δ<radius u :=
    Filter.eventually_all.mpr fun u =>
      (eventually_lt_nhds (positiveRadius u)).filter_mono nhdsWithin_le_nhds
  have positiveδ : ∀ᶠ δ:ℝ in 𝓝[>] 0, 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,δpos,small⟩ := (positiveδ.and allSmall).exists
  refine ⟨δ,δpos,?_⟩
  intro u hu s hs close
  exact control ⟨u,hu⟩ s hs (close.trans (small ⟨u,hu⟩))

/-- The endpoints of every localized private edit satisfy a prescribed
source budget when its actual room is sufficiently small in ambient space. -/
theorem LocalizedLoss.cut_endpoints_close
    {K : AnalyticKnot} {a t i ε δ η : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E) (small : ε≤δ)
    (control : ∀u∈physicalSites K a t, ∀s∈Icc a t,
      dist (K.curve s) (K.curve u)<δ → |s-u|<η) :
    ∀j∈E.D.sites, |(E.D.cut j).1-j|<η ∧ |(E.D.cut j).2-j|<η := by
  intro j hj
  have anchor : E.a=a := loc.anchor
  obtain ⟨left,throughLeft,throughRight,right⟩ := E.D.order j hj
  have cutOrder : (E.D.cut j).1<(E.D.cut j).2 := throughLeft.trans throughRight
  have sourceLeft : (E.D.cut j).1∈Icc a t :=
    ⟨by simpa only [anchor] using left.le,(cutOrder.trans (right.trans loc.bracket.2.1)).le⟩
  have sourceRight : (E.D.cut j).2∈Icc a t :=
    ⟨sourceLeft.1.trans cutOrder.le,(right.trans loc.bracket.2.1).le⟩
  have leftNear : dist (K.curve (E.D.cut j).1) (K.curve j)<ε :=
    loc.support j (E.D.localArc j hj ⟨(E.D.cut j).1,left_mem_Icc.mpr cutOrder.le,rfl⟩)
  have rightNear : dist (K.curve (E.D.cut j).2) (K.curve j)<ε :=
    loc.support j (E.D.localArc j hj ⟨(E.D.cut j).2,right_mem_Icc.mpr cutOrder.le,rfl⟩)
  exact ⟨control j ((loc.sites j).mp hj) _ sourceLeft (leftNear.trans_le small),
    control j ((loc.sites j).mp hj) _ sourceRight (rightNear.trans_le small)⟩

/-- From any knotted analytic curve, the actual fixed-return pair with
opposite knot statuses can be prepared under any prescribed common source
and return budget.  The finite physical contact set and original transition
are fixed before that budget is requested. -/
theorem prepared_fixed_return_source_close (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) :
    ∃a∈Ico (0:ℝ) 1, Exposed K a ∧
      (Intrexagon.obstructedSecants K a).Countable ∧
    ∃t∈Ioo a (a+1), contact K a t ∧
    ∃i∈physicalSites K a t,
      ∀η>(0:ℝ), ∃(ε:ℝ) (E:Event K) (f:ℝ),
        LocalizedLoss K a t i ε E ∧ Intrexagon.SourceCutGraphs E.D ∧
        f∈Ioo E.L E.R ∧ |f-t|<η ∧ ReturnCenter K a f ∧ f∉E.D.events ∧
        (∀j∈E.D.sites, |(E.D.cut j).1-j|<η ∧ |(E.D.cut j).2-j|<η) ∧
        ((IsUnknot (shortcut K a f) ∧ ¬IsUnknot (E.D.family f)) ∨
          (¬IsUnknot (shortcut K a f) ∧ IsUnknot (E.D.family f))) := by
  obtain ⟨a,ha,exposed,partners,t,turn,physical,i,site,prepared⟩ :=
    prepared_fixed_return_opposite_at_all_scales K knotted
  refine ⟨a,ha,exposed,partners,t,turn,physical,i,site,?_⟩
  intro η positive
  obtain ⟨δ,positiveδ,control⟩ := finite_source_close_of_curve_close K turn.2
    (finite_physicalSites K a t) (fun _ hu => Ioo_subset_Icc_self hu.1) positive
  obtain ⟨E,f,loc,graphs,inInterval,near,generic,regular,opposite⟩ :=
    prepared (min δ η) (lt_min positiveδ positive)
  refine ⟨min δ η,E,f,loc,graphs,inInterval,near.trans_le (min_le_right _ _),
    generic,regular,?_,opposite⟩
  exact LocalizedLoss.cut_endpoints_close loc (min_le_left _ _) control

end
end Trefoil.FixedReturn
