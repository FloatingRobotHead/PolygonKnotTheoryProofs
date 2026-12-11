import IntrexagonAvailability436
import IntrexagonEventRestoration436
import IntrexagonOrderedEvent436

/-!
# Restoring unavailable earlier cuts

A return direction outside the projected original-arc hull supplies a supporting
plane through the return. Goodness of the chosen cut forces one of its interior
endpoints strictly into the supporting halfspace. The entire graph interpolation
therefore misses the return, and the relative graph restoration applies.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

/-- A strictly interior original source interval misses a contact-free return,
including the two endpoints of the return. -/
theorem original_interval_misses_regular_return (K : AnalyticKnot)
    {a l r b : ℝ} (al : a<l) (rb : r<b) (short : b<a+1)
    (regular : ¬contact K a b) :
    Disjoint (K.curve '' Icc l r)
      (edge (K.curve a) (K.curve b) '' Icc (0:ℝ) 1) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨w,hw,eq⟩
  have as : a<s := al.trans_le hs.1
  have sb : s<b := hs.2.trans_lt rb
  by_cases atStart : w=0
  · subst w
    exact curve_distinct_short K as (by linarith) (by simpa [edge] using eq.symm)
  by_cases atEnd : w=1
  · subst w
    exact curve_distinct_short K sb (by linarith) (by simpa [edge] using eq)
  exact regular ⟨s,⟨as,sb⟩,w,⟨lt_of_le_of_ne hw.1 (Ne.symm atStart),
    lt_of_le_of_ne hw.2 atEnd⟩,eq.symm⟩

/-- A good cut strictly inside an unavailable original source interval has an
interpolation track disjoint from the entire actual return. -/
theorem unavailable_interval_graph_track_clear
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] V)
    (chart : Function.Surjective (fun x => (ρ x,P x)))
    {a b l r c d R i : ℝ} {W : Set Space}
    (g : Intrexagon.GraphCutData K a R i W (l,r)) (G : GoodCut K)
    (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (leftInside : l∈Ioo c d) (rightInside : r∈Ioo c d)
    (planeA : G.normal (K.curve a)=G.level)
    (planeL : G.normal (K.curve l)=G.level)
    (planeR : G.normal (K.curve r)=G.level)
    (positiveReturn : 0<ρ (K.curve b-K.curve a))
    (positive : ∀ s∈Icc c d, 0<ρ (K.curve s-K.curve a))
    (outside : (ρ (K.curve b-K.curve a))⁻¹ • P (K.curve b-K.curve a) ∉
      interior (convexHull ℝ
        ((fun s => (ρ (K.curve s-K.curve a))⁻¹ • P (K.curve s-K.curve a)) '' Icc c d)))
    (regular : ¬contact K a b) :
    Disjoint (Cap.graphChordTrack K.curve g.height l r)
      (edge (K.curve a) (K.curve b) '' Icc (0:ℝ) 1) := by
  have full := Intrexagon.Availability.projected_knot_hull_interior_nonempty
    K nonplanar ρ P chart (leftInside.1.trans leftInside.2) positive
  obtain ⟨H,nonzero,returnPlane,side⟩ :=
    Intrexagon.Availability.supporting_plane_of_not_mem_projected_hull
      ρ P chart (A := K.curve a) (D := K.curve b) (S := K.curve '' Icc c d)
      positiveReturn (by rintro _ ⟨s,hs,rfl⟩; exact positive s hs)
      (by simpa only [image_image,Function.comp_def] using full)
      (by simpa only [image_image,Function.comp_def] using outside)
  have onSide (s : ℝ) (hs : s∈Ioo c d) : H (K.curve a)≤H (K.curve s) :=
    side _ ⟨s,Ioo_subset_Icc_self hs,rfl⟩
  have strict := Intrexagon.RelativeGraph.good_cut_strict_endpoint G leftInside rightInside
    planeA planeL planeR (curve_distinct_short K al (by linarith))
    (curve_distinct_short K (al.trans lr) (by linarith))
    (curve_distinct_short K lr (by linarith)) H nonzero rfl onSide
  apply Intrexagon.RelativeGraph.graphChordTrack_disjoint_of_halfspace K.curve lr
    g.height g.increasing H ?_ strict ?_
    (original_interval_misses_regular_return K al rb short regular)
  · intro s hs
    exact onSide s ⟨leftInside.1.trans_le hs.1,hs.2.trans_lt rightInside.2⟩
  · rintro _ ⟨u,_,rfl⟩
    simp only [edge,map_add,map_smul,smul_eq_mul,returnPlane]
    ring

/-- Source-ordered private rooms already give the required track clearance for
every cut later than the focus at its actual event. -/
theorem later_interval_graph_track_clear
    {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)
    (ordered : SourceOrderedPrivateCuts E.D) {j : ℝ} (later : j∈E.D.laterSites C.i)
    (g : Intrexagon.GraphCutData K E.a E.R j (E.D.room j) (E.D.cut j)) :
    Disjoint (Cap.graphChordTrack K.curve g.height (E.D.cut j).1 (E.D.cut j).2)
      (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1) := by
  obtain ⟨site,ij⟩ := Finset.mem_filter.mp later
  obtain ⟨hv,hw,_,_,_,_⟩ := C.central_fraction_bounds
  have event : E.b∈secantEvents K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.L E.R :=
    ⟨⟨(E.times.2.1.trans E.times.2.2.1).le,
      (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩,C.v,hv,C.w,hw,C.crossing⟩
  have apart := ordered C.i C.site j site ij E.b event
  have forward : Disjoint (E.D.room j)
      (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1) := by
    rw [EndpointBall.revClosedSegment]
    exact apart
  have order := E.D.order j site
  exact forward.mono_left (graph_cut_track_subset_room g (order.2.1.trans order.2.2.1).le)

end
end Trefoil.OneHole.Extraction
