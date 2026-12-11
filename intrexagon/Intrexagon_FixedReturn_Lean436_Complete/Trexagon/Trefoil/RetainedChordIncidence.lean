import TrexagonCompat
import Trefoil.LocalizedClosureClearance
import Trefoil.AngularSiteClearance
import SingleContactPrivateSides
import SourceLoopMetric

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric PhysicalWall Tangle
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

noncomputable def chordHitTimes (K : AnalyticKnot) (arc side : ℝ × ℝ) : Set ℝ :=
  {s ∈ Icc arc.1 arc.2 | K.curve s ∈ sourceChord K side}

theorem finite_chord_hit_times (K : AnalyticKnot) (arc side : ℝ × ℝ) :
    (chordHitTimes K arc side).Finite := by
  apply (finite_line_hits K (K.curve side.1) (K.curve side.2 - K.curve side.1) arc.1 arc.2).subset
  rintro s ⟨hs,u,hu,hit⟩
  refine ⟨hs,u,?_⟩
  rw [←hit]
  unfold edge
  module

theorem retained_chord_incidence_near (span : t < a+1) (arc side : Marks → ℝ × ℝ)
    (ca : Continuous arc) (cd : Continuous side) (order : (arc ((a,i),(i,t))).1 < (arc ((a,i),(i,t))).2)
    {U : Set ℝ} (op : IsOpen U) (cover : chordHitTimes K (arc ((a,i),(i,t))) (side ((a,i),(i,t))) ⊆ U) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      let m := eventMarks E i
      chordHitTimes K (arc m) (side m) ⊆ U := by
  let m : Marks := ((a,i),(i,t))
  let time (x : Marks × (Time × Time)) := (1-x.2.1.val)*(arc x.1).1+x.2.1.val*(arc x.1).2
  let chord (x : Marks × (Time × Time)) :=
    edge (K.curve (side x.1).1) (K.curve (side x.1).2) x.2.2.val
  have ct : Continuous time := by unfold time; fun_prop
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have ce : Continuous chord := by unfold chord edge; fun_prop
  let bad : Set (Marks × (Time × Time)) := {x | K.curve (time x) = chord x ∧ time x ∉ U}
  have closed : IsClosed bad := (isClosed_eq (ck.comp ct) ce).inter (op.isClosed_compl.preimage ct)
  have safe : m ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨_,x,y⟩,⟨hit,miss⟩,rfl⟩
    exact miss (cover ⟨GraphMotion.source_arc_parameter_mem order.le x.property,y.val,y.property,hit.symm⟩)
  have inc : ∀ᶠ z : Marks in 𝓝 m, (arc z).1 < (arc z).2 :=
    (isOpen_lt (continuous_fst.comp ca) (continuous_snd.comp ca)).mem_nhds order
  obtain ⟨δ,pos,near⟩ := event_marks_in_neighborhood (K:=K) span
    (inc.and ((isClosedMap_fst_of_compactSpace _ closed).isOpen_compl.mem_nhds safe))
  refine ⟨δ,pos,?_⟩
  intro E loc
  let M := eventMarks E i
  obtain ⟨lt,none⟩ := near E loc
  change chordHitTimes K (arc M) (side M) ⊆ U
  rintro s ⟨hs,y,hy,hit⟩
  by_contra outside
  let p := arc M
  have dp : 0 < p.2 - p.1 := sub_pos.mpr lt
  let x : Time := ⟨(s-p.1)/(p.2-p.1), div_nonneg (sub_nonneg.mpr hs.1) dp.le,
    (div_le_one dp).mpr (sub_le_sub_right hs.2 _)⟩
  have atTime : time (M,x,⟨y,hy⟩) = s := by
    change (1-(s-p.1)/(p.2-p.1))*p.1 + ((s-p.1)/(p.2-p.1))*p.2 = s
    field_simp [dp.ne'] <;> ring
  exact none ⟨(M,x,⟨y,hy⟩),⟨atTime ▸ hit.symm,atTime ▸ outside⟩,rfl⟩

theorem aligned_original_hit_order (at' : a < t) (align : Aligned (source K a t) (axis K a t))
    {s u x y : ℝ} (hs : s ∈ Icc a t) (hu : u ∈ Icc a t)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (left : K.curve s = edge (K.curve a) (K.curve t) x)
    (right : K.curve u = edge (K.curve a) (K.curve t) y) (xy : x < y) : s < u := by
  have dt := sub_pos.mpr at'
  let mark (z : ℝ) := (t-z)/(t-a)
  have valid (z : ℝ) (hz : z ∈ Icc a t) : mark z ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hz.2) dt.le,(div_le_one dt).mpr (by linarith [hz.1])⟩
  have expr (z v : ℝ) (hit : K.curve z = edge (K.curve a) (K.curve t) v) :
      source K a t (mark z) = (1-v) • axis K a t := by
    have param : (1-mark z)*t+mark z*a=z := by dsimp [mark]; field_simp [dt.ne'] <;> ring
    rw [source,param,hit]
    unfold edge axis
    module
  have earlier := align _ (valid u hu) _ (valid s hs) (1-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩
    (1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ (expr u y right) (expr s x left) (by linarith)
  have diff := (div_lt_div_iff_of_pos_right dt).mp earlier
  linarith

theorem aligned_mixed_hit_times (site : i ∈ physicalSites K a t) (span : t<a+1)
    (align : Aligned (source K a t) (axis K a t)) :
    chordHitTimes K (a,i) (i,t) = {i} ∧ chordHitTimes K (i,t) (a,i) = {i} := by
  obtain ⟨z,hz,iz⟩ := site.2
  have at' := site.1.1.trans site.1.2
  have inj {s : ℝ} (hs : s ∈ Icc a t) (same : K.curve s = K.curve i) : s = i := by
    rcases lt_trichotomy s i with h | h | h
    · exact (curve_distinct_short K h (by linarith [hs.1,site.1.2]) same.symm).elim
    · exact h
    · exact (curve_distinct_short K h (by linarith [hs.2,site.1.1]) same).elim
  constructor
  · ext s
    constructor
    · rintro ⟨hs,v,hv,hit⟩
      change s = i
      have st : s ∈ Icc a t := ⟨hs.1,hs.2.trans site.1.2.le⟩
      have eq : K.curve s = edge (K.curve a) (K.curve t) ((1-v)*z+v) := by
        rw [←hit,iz]; unfold edge; module
      rcases hv.1.eq_or_lt with hv0 | hvp
      · exact inj st (by simpa [←hv0,edge] using! hit.symm)
      · have inc : z < (1-v)*z+v := by nlinarith [mul_pos hvp (sub_pos.mpr hz.2)]
        have bound : (1-v)*z+v ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hz.2.le)]
        exact (not_lt_of_ge hs.2 (aligned_original_hit_order at' align (Ioo_subset_Icc_self site.1)
          st (Ioo_subset_Icc_self hz) ⟨hz.1.le.trans inc.le,bound⟩ iz eq inc)).elim
    · rintro rfl
      exact ⟨right_mem_Icc.mpr site.1.1.le,0,left_mem_Icc.mpr zero_le_one,by simp [edge]⟩
  · ext s
    constructor
    · rintro ⟨hs,v,hv,hit⟩
      change s = i
      have st : s ∈ Icc a t := ⟨site.1.1.le.trans hs.1,hs.2⟩
      have eq : K.curve s = edge (K.curve a) (K.curve t) (v*z) := by
        rw [←hit,iz]; unfold edge; module
      rcases hv.2.eq_or_lt with hv1 | hvl
      · exact inj st (by simpa [hv1,edge] using! hit.symm)
      · have inc : v*z < z := by nlinarith [mul_pos (sub_pos.mpr hvl) hz.1]
        exact (not_lt_of_ge hs.1 (aligned_original_hit_order at' align st (Ioo_subset_Icc_self site.1)
          ⟨mul_nonneg hv.1 hz.1.le,inc.le.trans hz.2.le⟩ (Ioo_subset_Icc_self hz) eq iz inc)).elim
    · rintro rfl
      exact ⟨left_mem_Icc.mpr site.1.2.le,1,right_mem_Icc.mpr zero_le_one,by simp [edge]⟩

private theorem reverse_chord_mem {A B x : Space} (inside : x ∈ edge B A '' Ioo (0:ℝ) 1) :
    x ∈ edge A B '' Ioo (0:ℝ) 1 := by
  obtain ⟨v,hv,rfl⟩ := inside
  exact ⟨1-v,⟨by linarith [hv.2],by linarith [hv.1]⟩,by unfold edge; module⟩

theorem aligned_event_closures_disjoint (D : ContactRuling K a t) (site : i ∈ physicalSites K a t)
    (span : t<a+1) (align : Aligned (source K a t) (axis K a t)) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b) := by
  obtain ⟨q,qp,d,dp,localClear⟩ := localized_sectors_and_sides_at_site K span
    (i:=i) (.inr (D.fans i ⟨site.1.1,site.1.2.trans span⟩))
  obtain ⟨left,right⟩ := aligned_mixed_hit_times site span align
  have core : ({i} : Set ℝ) ⊆ ball i q := singleton_subset_iff.mpr (mem_ball_self qp)
  obtain ⟨l,lp,nearL⟩ := retained_chord_incidence_near (K:=K) (i:=i) span Prod.fst Prod.snd
    continuous_fst continuous_snd site.1.1 isOpen_ball (left ▸ core)
  obtain ⟨r,rp,nearR⟩ := retained_chord_incidence_near (K:=K) (i:=i) span Prod.snd Prod.fst
    continuous_snd continuous_fst site.1.2 isOpen_ball (right ▸ core)
  refine ⟨min d (min l r),lt_min dp (lt_min lp rp),?_⟩
  intro E loc C
  obtain ⟨_,_,_,_,_,avoid⟩ := localClear E.toCrossingWindow (loc.mono (min_le_left ..))
  have clear := avoid 0 0 zero_lt_one
  have first := nearL E (loc.mono ((min_le_right ..).trans (min_le_left ..)))
  have last := nearR E (loc.mono ((min_le_right ..).trans (min_le_right ..)))
  have label := C.active_site_eq loc
  apply (event_closures_disjoint_iff E C).mpr
  rw [label]
  have inRange {s : ℝ} (h : s ∈ ball i q) : s ∈ Icc (i-q) (i+q) := by
    rw [mem_ball,Real.dist_eq,abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  constructor
  · apply disjoint_left.mpr
    rintro x ⟨s,hs,rfl⟩ chord
    have atCut := first (show s ∈ chordHitTimes K (eventMarks E i).1 (eventMarks E i).2
      from ⟨hs,(image_mono Ioo_subset_Icc_self) (reverse_chord_mem chord)⟩)
    exact disjoint_left.mp clear (.inr (.inr chord))
      ⟨s,⟨inRange atCut,fun removed => (not_lt_of_ge hs.2) removed.1⟩,rfl⟩
  · apply disjoint_left.mpr
    rintro x chord ⟨s,hs,rfl⟩
    have onSide := reverse_chord_mem chord
    have atCut := last (show s ∈ chordHitTimes K (eventMarks E i).2 (eventMarks E i).1
      from ⟨hs,(image_mono Ioo_subset_Icc_self) onSide⟩)
    exact disjoint_left.mp clear (.inl (.inr onSide))
      ⟨s,⟨inRange atCut,fun removed => (not_lt_of_ge hs.1) removed.2⟩,rfl⟩

theorem late_closure_iff_near_remaining_hits (D : ContactRuling K a t) (site : i ∈ physicalSites K a t)
    (span : t<a+1) (terminal : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    {U : Set ℝ} (op : IsOpen U)
    (cover : ∀ s ∈ chordHitTimes K (i,t) (i,t), s ≠ i → s ≠ t → s ∈ U) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      let r := (E.D.cut i).2
      simpleClosure K r E.b ↔
        ∀ s ∈ Icc r E.b, s ∈ U → K.curve s ∉ edge (K.curve E.b) (K.curve r) '' Ioo 0 1 := by
  obtain ⟨q,qp,d,dp,localClear⟩ := localized_sectors_and_sides_at_site K span
    (i:=i) (.inr (D.fans i ⟨site.1.1,site.1.2.trans span⟩))
  obtain ⟨b,bp,e,ep,ends⟩ := localized_private_sides_avoid_endpoints K site D.anchor terminal
  have all : chordHitTimes K (i,t) (i,t) ⊆ ball i q ∪ (ball t b ∪ U) := by
    intro s hs
    rcases eq_or_ne s i with rfl | ni
    · exact .inl (mem_ball_self qp)
    rcases eq_or_ne s t with rfl | nt
    · exact .inr (.inl (mem_ball_self bp))
    exact .inr (.inr (cover s hs ni nt))
  obtain ⟨w,wp,near⟩ := retained_chord_incidence_near (K:=K) (i:=i) span Prod.snd Prod.snd
    continuous_snd continuous_snd site.1.2 (isOpen_ball.union (isOpen_ball.union op)) all
  refine ⟨min w (min d e),lt_min wp (lt_min dp ep),?_⟩
  intro E loc
  obtain ⟨_,_,_,_,_,inside⟩ := localClear E.toCrossingWindow (loc.mono ((min_le_right ..).trans (min_le_left ..)))
  have clear := inside 0 0 zero_lt_one
  have last := ends E (loc.mono ((min_le_right ..).trans (min_le_right ..)))
  dsimp only
  constructor
  · intro simple s hs _ hit
    exact disjoint_left.mp simple hit ⟨s,hs,rfl⟩
  · intro other
    apply disjoint_left.mpr
    rintro _ chord ⟨s,hs,rfl⟩
    have atCut := near E (loc.mono (min_le_left ..)) (show s ∈ chordHitTimes K
      (eventMarks E i).2 (eventMarks E i).2 from ⟨hs,(image_mono Ioo_subset_Icc_self) (reverse_chord_mem chord)⟩)
    rcases atCut with active | endpoint | remaining
    · rw [mem_ball,Real.dist_eq,abs_lt] at active
      exact disjoint_left.mp clear (.inr (.inr chord)) ⟨s,
        ⟨⟨by linarith [active.1],by linarith [active.2]⟩,fun removed => (not_lt_of_ge hs.1) removed.2⟩,rfl⟩
    · rw [mem_ball,Real.dist_eq,abs_lt] at endpoint
      exact disjoint_left.mp last (.inr chord) ⟨s,.inr ⟨by linarith [endpoint.1],hs.2⟩,rfl⟩
    · exact other s hs remaining chord

theorem late_closure_at_last_site (D : ContactRuling K a t) (site : i ∈ physicalSites K a t)
    (span : t<a+1) (last : ∀ s ∈ physicalSites K a t, s ≤ i)
    (terminal : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow, simpleClosure K (E.D.cut C.i).2 E.b := by
  have empty : ∀ s ∈ chordHitTimes K (i,t) (i,t), s ≠ i → s ≠ t → s ∈ (∅ : Set ℝ) := by
    obtain ⟨z,hz,iz⟩ := site.2
    rintro s ⟨hs,v,hv,hit⟩ ni nt
    have is' := lt_of_le_of_ne hs.1 ni.symm
    have st := lt_of_le_of_ne hs.2 nt
    have v1 : v < 1 := lt_of_le_of_ne hv.2 (fun one =>
      curve_distinct_short K st (by linarith [is',site.1.1]) (by simpa [one,edge] using! hit))
    have h : s ∈ physicalSites K a t := by
      refine ⟨⟨site.1.1.trans is',st⟩,(1-v)*z+v,⟨?_,?_⟩,?_⟩
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr v1) hz.1) hv.1
      · nlinarith [mul_pos (sub_pos.mpr v1) (sub_pos.mpr hz.2)]
      · rw [←hit,iz]; unfold edge; module
    exact ((not_lt_of_ge (last s h)) is').elim
  obtain ⟨δ,dp,regular⟩ := late_closure_iff_near_remaining_hits D site span terminal isOpen_empty empty
  refine ⟨δ,dp,fun E loc C => ?_⟩
  rw [C.active_site_eq loc]
  exact (regular E loc).mpr (fun _ _ h => h.elim)

end
end Trefoil.OneHole.Extraction.ProofBlocks
