import IntrexagonOrderedCone436
import PhysicalEventApproximation

/-!
# A uniform budget for late arcs and their corner triangles

The budget is fixed at the original physical contact. It controls the actual
terminal point, the whole late source arc, the crossing point, and the remaining
spectator chords simultaneously.
-/

namespace Trefoil.Intrexagon
open Set Metric Filter AlignedCut OneHole OneHole.Extraction
open scoped Topology
noncomputable section
open private finite_physicalSites from PhysicalEventApproximation

private theorem sweep_sweep (o : Space) (S : Set Space) :
    sweep o (sweep o S)=sweep o S := by
  apply Set.Subset.antisymm
  · rintro y ⟨r,hr,z,⟨s,hs,x,hx,zx⟩,yz⟩
    refine ⟨r*s,⟨mul_nonneg hr.1 hs.1,mul_le_one₀ hr.2 hs.1 hs.2⟩,x,hx,?_⟩
    rw [yz,zx]
    module
  · intro y hy
    exact ⟨1,by simp,y,hy,by simp⟩

private theorem mem_sweep (o : Space) {S : Set Space} {x : Space} (hx : x∈S) :
    x∈sweep o S := ⟨1,by simp,x,hx,by simp⟩

private theorem edge_dist_le {A B C D : Space} {s ε : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ac : dist A C≤ε) (bd : dist B D≤ε) :
    dist (edge A B s) (edge C D s)≤ε := by
  rw [dist_eq_norm] at ac bd ⊢
  calc
    ‖edge A B s-edge C D s‖=‖(1-s) • (A-C)+s • (B-D)‖ := by
      congr 1; unfold edge; module
    _ ≤ ‖(1-s) • (A-C)‖+‖s • (B-D)‖ := norm_add_le _ _
    _ = (1-s)*‖A-C‖+s*‖B-D‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,
        abs_of_nonneg (sub_nonneg.mpr hs.2)]
    _ ≤ (1-s)*ε+s*ε := add_le_add
      (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left bd hs.1)
    _ = ε := by ring

private theorem triangle_near_old_cone {P D R Q O : Space} {T : Set Space} {ε : ℝ}
    (qT : Q∈T) (pQ : dist P Q≤ε) (rQ : dist R Q≤ε) (dO : dist D O≤ε) :
    triangleDisk P D R⊆balls ε (sweep O T) := by
  rintro z ⟨⟨u,v⟩,rfl⟩
  refine ⟨edge (edge Q O u) Q v,?_,edge_dist_le v.property
    (edge_dist_le u.property pQ dO) rQ⟩
  refine ⟨1-(1-(v:ℝ))*(u:ℝ),?_,Q,qT,?_⟩
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr v.property.2) u.property.1,
        mul_le_one₀ (sub_le_self 1 v.property.1) u.property.1 u.property.2]
    · nlinarith [mul_nonneg (sub_nonneg.mpr v.property.2) u.property.1]
  · unfold edge
    module

/-- A point known to avoid the original late cone has uniform clearance from
nearby late arcs together with their entire closed corner triangles. -/
theorem near_late_arc_and_corner_clear {K : AnalyticKnot} {a i j t x : ℝ}
    (exposed : Exposed K a) (aj : a<j) (jt : j≤t) (short : t<a+1)
    (station : K.curve i=edge (K.curve a) (K.curve t) x) (x1 : x<1)
    (later : ∀ s∈Icc j t, ∀ z∈Ioo (0:ℝ) 1,
      K.curve s=edge (K.curve a) (K.curve t) z → x<z) :
    ∃ δ>0, ∀ (r b : ℝ) (P : Space) (J : Set Space),
      |r-j|<δ → |b-t|<δ → dist P (K.curve j)≤δ →
      J⊆balls δ {K.curve i} →
      Disjoint (sweep (K.curve b)
        (K.curve '' Icc r b ∪ triangleDisk P (K.curve b) (K.curve r))) J := by
  let S := K.curve '' Icc j t
  let T := sweep (K.curve t) S
  have compactS : IsCompact S := isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous
  have clear : Disjoint (sweep (K.curve t) T) {K.curve i} := by
    rw [show T=sweep (K.curve t) S from rfl,sweep_sweep]
    exact Set.disjoint_singleton_right.mpr
      (earlier_original_point_misses_late_cone exposed aj jt short station x1 later)
  obtain ⟨ε,ep,budget⟩ := stable_cone_clearance (sweep_compact _ compactS) isClosed_singleton clear
  have cont := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨d,dp,interval⟩ := interval_image_subset_balls jt (cont.continuousAt) (cont.continuousAt) ep
  obtain ⟨e,epos,atJ⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=j)) ε ep
  obtain ⟨f,fpos,atT⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=t)) ε ep
  let δ := min ε (min d (min e f))
  have δε : δ≤ε := min_le_left ..
  have δd : δ≤d := (min_le_right ..).trans (min_le_left ..)
  have δe : δ≤e := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have δf : δ≤f := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨δ,lt_min ep (lt_min dp (lt_min epos fpos)),?_⟩
  intro r b P J rj bt pj nearJ
  have dO : dist (K.curve b) (K.curve t)≤ε := (atT (by
    rw [Real.dist_eq]; exact bt.trans_le δf)).le
  have rQ : dist (K.curve r) (K.curve j)≤ε := (atJ (by
    rw [Real.dist_eq]; exact rj.trans_le δe)).le
  apply budget (K.curve b) _ J dO
  · apply union_subset
    · intro y hy
      obtain ⟨z,hz,yz⟩ := interval r b (rj.trans_le δd) (bt.trans_le δd) hy
      exact ⟨z,mem_sweep _ hz,yz⟩
    · exact triangle_near_old_cone ⟨j,left_mem_Icc.mpr jt,rfl⟩ (pj.trans δε) rQ dO
  · intro y hy
    obtain ⟨z,hz,yz⟩ := nearJ hy
    exact ⟨z,hz,yz.trans δε⟩

/-- A spatial neighborhood of an interior original point determines its source
parameter within one whole period. -/
theorem original_point_source_window (K : AnalyticKnot) {a i δ : ℝ}
    (before : a < i) (after : i < a+1) (dp : 0 < δ) :
    ∃ ε>0, ∀ s∈Icc a (a+1), dist (K.curve s) (K.curve i)<ε → |s-i|<δ := by
  let T := K.curve '' (Icc a (a+1) \ Ioo (i-δ) (i+δ))
  have compact : IsCompact T := (isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image
    (K.analytic.contDiff (n:=1)).continuous
  have miss : K.curve i∉T := by
    rintro ⟨s,hs,eq⟩
    rcases lt_trichotomy s i with si|rfl|is
    · exact (curve_distinct_short K si (by linarith [hs.1.1])).symm eq
    · exact hs.2 ⟨sub_lt_self _ dp,lt_add_of_pos_right _ dp⟩
    · exact curve_distinct_short K is (by linarith [hs.1.2]) eq
  obtain ⟨ε,ep,free⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds miss)
  refine ⟨ε,ep,?_⟩
  intro s hs near
  have bound : s∈Ioo (i-δ) (i+δ) := by
    by_contra out
    exact free near ⟨s,⟨hs,out⟩,rfl⟩
  rw [abs_lt]
  constructor <;> linarith [bound.1,bound.2]

/-- The actual late arc and closed corner at a sufficiently localized edited
event miss the entire earlier spectator room. -/
theorem localized_late_cone_clearance {K : AnalyticKnot} {a i j t x : ℝ}
    (exposed : Exposed K a) (aj : a<j) (jt : j<t) (short : t<a+1)
    (station : K.curve i=edge (K.curve a) (K.curve t) x) (x1 : x<1)
    (later : ∀ s∈Icc j t, ∀ z∈Ioo (0:ℝ) 1,
      K.curve s=edge (K.curve a) (K.curve t) z → x<z) :
    ∃ ε>0, ∀ (h : ℝ) (E : CrossingWindow K), LocalizedLoss K a t h ε E →
      j∈E.D.sites → ∀ P∈cutEdge K (E.D.cut j),
      Disjoint (sweep (K.curve E.b)
        (K.curve '' Icc (E.D.cut j).2 E.b ∪
          triangleDisk P (K.curve E.b) (K.curve (E.D.cut j).2))) (E.D.room i) := by
  obtain ⟨δ,dp,clear⟩ := near_late_arc_and_corner_clear exposed aj jt.le short station x1 later
  obtain ⟨η,ηp,source⟩ := original_point_source_window K aj (jt.trans short) dp
  let ε := min δ η
  refine ⟨ε,lt_min dp ηp,?_⟩
  intro h E loc site P pcut
  obtain ⟨al,lj,jr,rL⟩ := E.D.order j site
  have rR : (E.D.cut j).2<E.R := rL.trans (E.times.2.1.trans
    (E.times.2.2.1.trans (E.times.2.2.2.1.trans E.times.2.2.2.2.1)))
  have period : (E.D.cut j).2∈Icc a (a+1) := by
    rw [←loc.anchor]
    exact ⟨(al.trans (lj.trans jr)).le,(rR.trans E.times.2.2.2.2.2).le⟩
  have closeR := loc.support j (E.D.localArc j site
    ⟨(E.D.cut j).2,right_mem_Icc.mpr (lj.trans jr).le,rfl⟩)
  have rj := source _ period ((show dist (K.curve (E.D.cut j).2) (K.curve j)<ε from closeR).trans_le (min_le_right ..))
  have bt : |E.b-t|<δ := by
    rw [abs_lt]
    have lb := E.times.2.1.trans E.times.2.2.1
    have br := E.times.2.2.2.1.trans E.times.2.2.2.2.1
    have small : ε≤δ := min_le_left ..
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2]
  have closeP := loc.support j (E.D.localEdge j site pcut)
  apply clear _ _ _ _ rj bt
  · exact (show dist P (K.curve j)<ε from closeP).le.trans (min_le_left ..)
  · intro y hy
    exact ⟨K.curve i,by simp,(show dist y (K.curve i)<ε from loc.support i hy).le.trans (min_le_left ..)⟩

/-- The exact station comparisons needed for one earlier room and one late arc. -/
def BeforeLateContacts (K : AnalyticKnot) (a t i j : ℝ) : Prop :=
  ∃ x∈Ioo (0:ℝ) 1, K.curve i=edge (K.curve a) (K.curve t) x ∧
    ∀ s∈Icc j t, ∀ z∈Ioo (0:ℝ) 1,
      K.curve s=edge (K.curve a) (K.curve t) z → x<z

/-- One positive spatial scale works for every admissible pair of physical
contacts. The scale is chosen before any of the auxiliary cuts. -/
theorem common_late_cone_clearance (K : AnalyticKnot) {a t : ℝ}
    (exposed : Exposed K a) (short : t<a+1) :
    ∃ ε>0, ∀ (h : ℝ) (E : CrossingWindow K), LocalizedLoss K a t h ε E →
      ∀ i∈physicalSites K a t, ∀ j∈physicalSites K a t,
      BeforeLateContacts K a t i j → j∈E.D.sites →
      ∀ P∈cutEdge K (E.D.cut j),
      Disjoint (sweep (K.curve E.b)
        (K.curve '' Icc (E.D.cut j).2 E.b ∪
          triangleDisk P (K.curve E.b) (K.curve (E.D.cut j).2))) (E.D.room i) := by
  classical
  let S := physicalSites K a t
  have fin : S.Finite := finite_physicalSites K a t
  have each (i : ℝ) (_hi : i∈S) (j : ℝ) (hj : j∈S) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ℝ) (E : CrossingWindow K),
        LocalizedLoss K a t h ε E → BeforeLateContacts K a t i j → j∈E.D.sites →
        ∀ P∈cutEdge K (E.D.cut j),
        Disjoint (sweep (K.curve E.b)
          (K.curve '' Icc (E.D.cut j).2 E.b ∪
            triangleDisk P (K.curve E.b) (K.curve (E.D.cut j).2))) (E.D.room i) := by
    by_cases order : BeforeLateContacts K a t i j
    · obtain ⟨x,hx,station,later⟩ := order
      obtain ⟨δ,dp,clear⟩ := localized_late_cone_clearance exposed hj.1.1 hj.1.2 short station hx.2 later
      filter_upwards [(eventually_lt_nhds dp).filter_mono nhdsWithin_le_nhds] with ε small
      intro h E loc _ site P hit
      exact clear h E (loc.mono small.le) site P hit
    · exact Eventually.of_forall (fun _ _ _ _ h => (order h).elim)
  have all := fin.eventually_all.mpr (fun i hi => fin.eventually_all.mpr (each i hi))
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,positive,clear⟩ := (pos.and all).exists
  refine ⟨ε,positive,?_⟩
  intro h E loc i hi j hj order site P hit
  exact clear i hi j hj h E loc order site P hit

/-- Every cut lies strictly inside any prescribed fixed source window around
its physical contact, once the spatial localization is sufficiently small. -/
theorem localized_cuts_in_windows (K : AnalyticKnot) {a t : ℝ} (short : t<a+1)
    (lo hi : ℝ → ℝ)
    (windows : ∀ j∈physicalSites K a t, lo j<j ∧ j<hi j) :
    ∃ ε>0, ∀ (h : ℝ) (E : CrossingWindow K), LocalizedLoss K a t h ε E →
      ∀ j∈E.D.sites, Icc (E.D.cut j).1 (E.D.cut j).2⊆Ioo (lo j) (hi j) := by
  classical
  let S := physicalSites K a t
  have fin : S.Finite := finite_physicalSites K a t
  have each (j : ℝ) (hj : j∈S) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ℝ) (E : CrossingWindow K),
        LocalizedLoss K a t h ε E → j∈E.D.sites →
          Icc (E.D.cut j).1 (E.D.cut j).2⊆Ioo (lo j) (hi j) := by
    let d := min (j-lo j) (hi j-j)
    have dp : 0<d := lt_min (sub_pos.mpr (windows j hj).1) (sub_pos.mpr (windows j hj).2)
    obtain ⟨η,ηp,source⟩ := original_point_source_window K hj.1.1 (hj.1.2.trans short) dp
    filter_upwards [(eventually_lt_nhds ηp).filter_mono nhdsWithin_le_nhds] with ε small
    intro h E loc site s hs
    obtain ⟨al,lj,jr,rL⟩ := E.D.order j site
    have LR : E.L<E.R := E.times.2.1.trans
      (E.times.2.2.1.trans (E.times.2.2.2.1.trans E.times.2.2.2.2.1))
    have period : s∈Icc a (a+1) := by
      rw [←loc.anchor]
      exact ⟨al.le.trans hs.1,(hs.2.trans_lt (rL.trans LR)).le.trans E.times.2.2.2.2.2.le⟩
    have near := loc.support j (E.D.localArc j site ⟨s,hs,rfl⟩)
    have bound := abs_lt.mp (source s period ((show dist (K.curve s) (K.curve j)<ε from near).trans small))
    have dl : d≤j-lo j := min_le_left ..
    have dh : d≤hi j-j := min_le_right ..
    constructor <;> linarith [bound.1,bound.2]
  have all := fin.eventually_all.mpr each
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,positive,clear⟩ := (pos.and all).exists
  refine ⟨ε,positive,?_⟩
  intro h E loc j site
  exact clear j ((loc.sites j).mp site) h E loc site

end
end Trefoil.Intrexagon
