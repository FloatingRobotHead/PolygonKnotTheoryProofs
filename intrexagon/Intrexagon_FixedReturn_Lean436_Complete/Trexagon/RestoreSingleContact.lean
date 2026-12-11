import TrexagonCompat
import RestoreEndpointSectors
import Trefoil.AngularSiteClearance
import SplitnessTransfer
import PhysicalWallTransition

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology

private theorem strip_in_sector {X A P : Space} {l u : ℝ} (upper : u<1) :
    Tangle.movingStrip X A P l u ⊆ sector X A P := by
  rintro _ ⟨⟨h,x⟩,⟨⟨hu,hx⟩,le⟩,rfl⟩
  exact mem_iUnion₂.mpr ⟨h,⟨(abs_nonneg _).trans le,hu.2.trans upper.le⟩,x,hx,rfl⟩

private theorem stripWithSide_in_sector {X A P : Space} {l u : ℝ} (upper : u < 1) :
    stripWithSide X A P l u ⊆ sector X A P := by
  apply union_subset (strip_in_sector upper)
  rintro _ ⟨k,hk,rfl⟩
  apply mem_iUnion₂.mpr
  have interval : 2*k-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  exact ⟨1,by simp,2*k-1,interval,by rw [Tangle.corner_straight X A P interval]; ring_nf⟩

theorem single_site_straightening (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (hi : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (exposed : Exposed K a)
    (active : SiteObservation K a t i)
    (moving : EndpointHeight K a t) :
    ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      let X := edge (K.curve l) (K.curve r) v
      X = edge (K.curve E.a) (K.curve E.b) w ∧
      (∀ g f : ℝ, f<1 →
        Disjoint (stripWithSide X (K.curve E.a) (K.curve l) g f ∪
          stripWithSide X (K.curve E.b) (K.curve r) g f)
          (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b)) ∧
      (∀ g∈Ioo (0:ℝ) 1, ¬SphereSeparated
        (K.curve '' Icc E.a l ∪ Tangle.cornerArc X (K.curve E.a) (K.curve l) g '' Icc (-1:ℝ) 1)
        (K.curve '' Icc r E.b ∪ Tangle.cornerArc X (K.curve E.b) (K.curve r) g '' Icc (-1:ℝ) 1) →
        ¬SphereSeparated (closedArc K E.a l) (closedArc K r E.b)) := by
  have anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a] := by
    apply linearIndependent_fin2.mpr
    refine ⟨K.regular a,?_⟩
    intro k called
    change k • deriv K.curve a = K.curve t - K.curve a at called
    apply PhysicalWall.exposed_no_tangent_secant exposed (curve_distinct_short K (hi.1.1.trans hi.1.2) span) k
    rw [called]; abel
  obtain ⟨s,sp,e,ep,ends⟩ := localized_sectors_and_sides_of_endpoint_height K hi anchor moving
  obtain ⟨q,qp,d,dp,mid⟩ := localized_sectors_and_sides_at_site K span active
  let R := Icc (a+s) (t-s) \ Ioo (i-q) (i+q)
  let W := (K.curve '' R)ᶜ
  have openW : IsOpen W := ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image
    (K.analytic.contDiff (n:=1)).continuous).isClosed.isOpen_compl
  have starts : K.curve a∈W := by
    rintro ⟨j,hj,eq⟩
    exact curve_distinct_short K (by linarith [hj.1.1] : a<j) (by linarith [hj.1.2]) eq
  have stops : K.curve t∈W := by
    rintro ⟨j,hj,eq⟩
    exact (curve_distinct_short K (by linarith [hj.1.2] : j<t) (by linarith [hj.1.1])).symm eq
  have cover : ∀ j∈physicalSites K a t, K.curve j∈W := by
    intro j hj
    rw [single j hj]
    rintro ⟨k,hk,eq⟩
    rcases lt_trichotomy k i with lt|eq'|gt
    · exact (curve_distinct_short K lt (by linarith [hk.1.1,hi.1.2])).symm eq
    · exact hk.2 (by rw [eq']; constructor <;> linarith)
    · exact curve_distinct_short K gt (by linarith [hk.1.2,hi.1.1]) eq
  obtain ⟨c,cp,off⟩ := localized_sectors_avoid_remote_source K hi openW starts stops cover
  let ε := min d (min e c)
  refine ⟨ε,lt_min dp (lt_min ep cp),?_⟩
  intro E h
  obtain ⟨v,hv,w,hw,hit,localClear⟩ := mid E (h.mono (min_le_left ..))
  have ends' := ends E (h.mono ((min_le_right ..).trans (min_le_left ..))) v (Ioo_subset_Icc_self hv)
  have off' := off E (h.mono ((min_le_right ..).trans (min_le_right ..))) v (Ioo_subset_Icc_self hv)
  let P := K.curve (E.D.cut i).1
  let Q := K.curve (E.D.cut i).2
  let X := edge P Q v
  let S := K.curve '' Icc E.a (E.D.cut i).1
  let T := K.curve '' Icc (E.D.cut i).2 E.b
  let strips (g f : ℝ) := stripWithSide X (K.curve E.a) P g f ∪ stripWithSide X (K.curve E.b) Q g f
  have clear (g f : ℝ) (fu : f<1) : Disjoint (strips g f) (S∪T) := by
    obtain ⟨al,li,ir,rL⟩ := E.D.order i h.active.1
    have rb := rL.trans (E.times.2.1.trans E.times.2.2.1)
    apply Set.disjoint_left.mpr
    rintro y hy source
    obtain ⟨x,hx,out,rfl⟩ : ∃ x∈Icc E.a E.b, x∉Ioo (E.D.cut i).1 (E.D.cut i).2 ∧ K.curve x=y := by
      rcases source with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
      · exact ⟨x,⟨hx.1,hx.2.trans ((li.trans ir).trans rb).le⟩,fun in' => (not_le_of_gt in'.1) hx.2,rfl⟩
      · exact ⟨x,⟨(al.trans (li.trans ir)).le.trans hx.1,hx.2⟩,fun in' => (not_le_of_gt in'.2) hx.1,rfl⟩
    by_cases early : x≤a+s
    · exact Set.disjoint_left.mp (ends' g f fu) hy ⟨x,Or.inl ⟨hx.1,early⟩,rfl⟩
    by_cases late : t-s≤x
    · exact Set.disjoint_left.mp (ends' g f fu) hy ⟨x,Or.inr ⟨late,hx.2⟩,rfl⟩
    by_cases cent : x∈Ioo (i-q) (i+q)
    · exact Set.disjoint_left.mp (localClear g f fu) hy ⟨x,⟨Ioo_subset_Icc_self cent,out⟩,rfl⟩
    have inR : x∈R := ⟨⟨(lt_of_not_ge early).le,(lt_of_not_ge late).le⟩,cent⟩
    apply Set.disjoint_left.mp off' ((union_subset_union (stripWithSide_in_sector fu) (stripWithSide_in_sector fu)) hy)
    exact ⟨⟨x,hx,rfl⟩,fun bad => bad ⟨x,inR,rfl⟩⟩
  refine ⟨v,hv,w,hw,hit,clear,?_⟩
  intro g hg ns
  exact nonsplit_private_loops_of_clear_interior K _ _ _ _ X _ hw hv hit rfl
    (E.D.transverse i h.active.1 E.b h.active.2) hg.1 hg.2 (fun u hu => (clear g u hu.2).mono_left
      (union_subset_union subset_union_left subset_union_left)) ns

theorem straightening_with_endpoint_height (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (hi : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : EndpointHeight K a t) :
    ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      let X := edge (K.curve l) (K.curve r) v
      X = edge (K.curve E.a) (K.curve E.b) w ∧
      (∀ g f : ℝ, f<1 →
        Disjoint (stripWithSide X (K.curve E.a) (K.curve l) g f ∪
          stripWithSide X (K.curve E.b) (K.curve r) g f)
          (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b)) ∧
      (∀ g∈Ioo (0:ℝ) 1, ¬SphereSeparated
        (K.curve '' Icc E.a l ∪ Tangle.cornerArc X (K.curve E.a) (K.curve l) g '' Icc (-1:ℝ) 1)
        (K.curve '' Icc r E.b ∪ Tangle.cornerArc X (K.curve E.b) (K.curve r) g '' Icc (-1:ℝ) 1) →
        ¬SphereSeparated (closedArc K E.a l) (closedArc K r E.b)) :=
  single_site_straightening K span hi single exposed (.inl active) moving

theorem straightening_with_open_sides_at_single_contact (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (hi : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      let X := edge (K.curve l) (K.curve r) v
      X = edge (K.curve E.a) (K.curve E.b) w ∧
      (∀ g f : ℝ, f<1 →
        Disjoint (stripWithSide X (K.curve E.a) (K.curve l) g f ∪
          stripWithSide X (K.curve E.b) (K.curve r) g f)
          (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b)) ∧
      (∀ g∈Ioo (0:ℝ) 1, ¬SphereSeparated
        (K.curve '' Icc E.a l ∪ Tangle.cornerArc X (K.curve E.a) (K.curve l) g '' Icc (-1:ℝ) 1)
        (K.curve '' Icc r E.b ∪ Tangle.cornerArc X (K.curve E.b) (K.curve r) g '' Icc (-1:ℝ) 1) →
        ¬SphereSeparated (closedArc K E.a l) (closedArc K r E.b)) :=
  straightening_with_endpoint_height K span hi single exposed active (endpointHeight_of_transverse moving)

theorem straightening_at_single_transverse_contact (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (hi : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      let X := edge (K.curve l) (K.curve r) v
      X = edge (K.curve E.a) (K.curve E.b) w ∧
      (∀ g f : ℝ, f<1 →
        Disjoint (Tangle.movingStrip X (K.curve E.a) (K.curve l) g f ∪
          Tangle.movingStrip X (K.curve E.b) (K.curve r) g f)
          (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b)) ∧
      (∀ g∈Ioo (0:ℝ) 1, ¬SphereSeparated
        (K.curve '' Icc E.a l ∪ Tangle.cornerArc X (K.curve E.a) (K.curve l) g '' Icc (-1:ℝ) 1)
        (K.curve '' Icc r E.b ∪ Tangle.cornerArc X (K.curve E.b) (K.curve r) g '' Icc (-1:ℝ) 1) →
        ¬SphereSeparated (closedArc K E.a l) (closedArc K r E.b)) := by
  obtain ⟨ε,ep,restore⟩ := straightening_with_open_sides_at_single_contact K span hi single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc
  obtain ⟨v,hv,w,hw,hit,clear,transfer⟩ := restore E loc
  exact ⟨v,hv,w,hw,hit,fun g f upper => (clear g f upper).mono_left
    (union_subset_union subset_union_left subset_union_left),transfer⟩

end Trefoil.OneHole.Extraction
