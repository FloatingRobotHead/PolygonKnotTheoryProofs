import TrexagonCompat
import SingleContactPrivateSides
import Trexagon

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology

private theorem edge_reverse_open (A B : Space) :
    edge B A '' Ioo (0:ℝ) 1 = edge A B '' Ioo 0 1 := by
  have sub (P Q : Space) : edge P Q '' Ioo (0:ℝ) 1 ⊆ edge Q P '' Ioo 0 1 := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,by unfold edge; module⟩
  exact Subset.antisymm (sub B A) (sub A B)

private theorem closedArc_open_side (K : AnalyticKnot) {a b : ℝ} (ab : a≤b) :
    closedArc K a b = K.curve '' Icc a b ∪ edge (K.curve b) (K.curve a) '' Ioo 0 1 := by
  apply Subset.antisymm
  · rintro y (src|⟨u,hu,rfl⟩)
    · exact Or.inl src
    rcases hu.1.eq_or_lt with z|lo
    · left
      refine ⟨b,right_mem_Icc.mpr ab,?_⟩
      simp [←z,edge]
    rcases hu.2.eq_or_lt with z|hi
    · left
      refine ⟨a,left_mem_Icc.mpr ab,?_⟩
      simp [z,edge]
    exact Or.inr ⟨u,⟨lo,hi⟩,rfl⟩
  · exact union_subset_union Subset.rfl (image_mono Ioo_subset_Icc_self)

private theorem straight_side_in_corner (X A P : Space) :
    edge A P '' Icc (0:ℝ) 1 ⊆ range (Tangle.cornerArc X A P 1) := by
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨2*u-1,?_⟩
  rw [Tangle.corner_straight X A P (by constructor <;> linarith [hu.1,hu.2])]
  ring_nf

theorem original_loops_geometry_of_side_clearance (K : AnalyticKnot)
    {a l r b v w : ℝ} (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    (ind : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    (clear : Disjoint (privateSides K a l r b)
      (K.curve '' Icc a l ∪ K.curve '' Icc r b)) :
    simpleClosure K a l ∧ simpleClosure K r b ∧
      Disjoint (closedArc K a l) (closedArc K r b) := by
  have simpleLeft : simpleClosure K a l := by
    rw [simpleClosure,edge_reverse_open]
    exact clear.mono (subset_union_left) (subset_union_left)
  have simpleRight : simpleClosure K r b :=
    clear.mono (subset_union_right) (subset_union_right)
  have sourceDisjoint : Disjoint (K.curve '' Icc a l) (K.curve '' Icc r b) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    exact curve_distinct_short K (by linarith [hs.2,ht.1])
      (by linarith [hs.1,ht.2]) eq
  have cornerDisjoint := (Tangle.oriented_connectors_at_heights
    (K.curve a) (K.curve b) (K.curve l) (K.curve r)
    (edge (K.curve l) (K.curve r) v) (deriv K.curve b) hv hw rfl hit ind
    1 zero_lt_one 1 zero_lt_one).2.2
  have sideDisjoint : Disjoint
      (edge (K.curve a) (K.curve l) '' Ioo (0:ℝ) 1)
      (edge (K.curve b) (K.curve r) '' Ioo (0:ℝ) 1) :=
    cornerDisjoint.mono
      ((image_mono Ioo_subset_Icc_self).trans (straight_side_in_corner _ _ _))
      ((image_mono Ioo_subset_Icc_self).trans (straight_side_in_corner _ _ _))
  refine ⟨simpleLeft,simpleRight,?_⟩
  rw [closedArc_open_side K al.le,closedArc_open_side K rb.le,edge_reverse_open (K.curve a) (K.curve l)]
  apply disjoint_union_left.mpr
  constructor
  · apply disjoint_union_right.mpr
    exact ⟨sourceDisjoint,(clear.mono subset_union_right subset_union_left).symm⟩
  · apply disjoint_union_right.mpr
    exact ⟨clear.mono subset_union_left subset_union_right,sideDisjoint⟩

theorem localized_single_original_loops_geometry (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      simpleClosure K E.a (E.D.cut i).1 ∧
      simpleClosure K (E.D.cut i).2 E.b ∧
      Disjoint (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b) := by
  obtain ⟨ε,ep,clear⟩ := localized_single_private_sides_clear K span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E h
  obtain ⟨al,li,ir,rL⟩ := E.D.order i h.active.1
  obtain ⟨_,v,hv,w,hw,hit⟩ := h.active.2
  have rb := rL.trans (E.times.2.1.trans E.times.2.2.1)
  have short := E.times.2.2.2.1.trans
    (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  exact original_loops_geometry_of_side_clearance K al (li.trans ir) rb short hv hw hit
    (E.D.transverse i h.active.1 E.b h.active.2) (clear E h)

theorem localized_single_original_loops_split (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      SphereSeparated (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b) := by
  obtain ⟨ε,ep,geometry⟩ := localized_single_original_loops_geometry K span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E h
  obtain ⟨simpleLeft,simpleRight,disjoint⟩ := geometry E h
  obtain ⟨al,li,ir,rL⟩ := E.D.order i h.active.1
  obtain ⟨_,v,hv,w,hw,hit⟩ := h.active.2
  have rb := rL.trans (E.times.2.1.trans E.times.2.2.1)
  have short := E.times.2.2.2.1.trans
    (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  by_contra nonsplit
  apply noHexagon
  apply trexagon_of_nonsplit_quad
  exact ⟨al,li.trans ir,rb,short,⟨v,hv,w,hw,hit⟩,
    ⟨E.b,by simp,E.D.transverse i h.active.1 E.b h.active.2⟩,
    simpleLeft,simpleRight,disjoint,nonsplit⟩

end Trefoil.OneHole.Extraction
