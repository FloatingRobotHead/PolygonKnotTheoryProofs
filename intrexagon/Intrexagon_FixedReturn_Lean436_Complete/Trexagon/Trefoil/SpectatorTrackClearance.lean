import TrexagonCompat
import Trefoil.SpectatorHeightWindows

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section
open private strand_in_disk from CrossingBands

private theorem track_in_ball (K : AnalyticKnot) (F : Space →L[ℝ] ℝ) {l r : ℝ}
    (lr : l≤r) (mono : StrictMonoOn (F ∘ K.curve) (Icc l r))
    {o : Space} {δ : ℝ} (inside : cutArc K (l,r) ⊆ ball o δ) :
    Cap.graphChordTrack K.curve F l r ⊆ ball o δ := by
  rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  have low := mono.monotoneOn (left_mem_Icc.mpr lr) hu hu.1
  have high := mono.monotoneOn hu (right_mem_Icc.mpr lr) hu.2
  change F (K.curve l)≤F (K.curve u) at low
  change F (K.curve u)≤F (K.curve r) at high
  have frac : (F (K.curve u)-F (K.curve l))/(F (K.curve r)-F (K.curve l))∈Icc (0:ℝ) 1 := by
    by_cases eq : F (K.curve r)=F (K.curve l)
    · simp [eq]
    · have d := sub_pos.mpr (lt_of_le_of_ne (low.trans high) (Ne.symm eq))
      exact ⟨div_nonneg (sub_nonneg.mpr low) d.le,(div_le_one d).mpr (sub_le_sub_right high _)⟩
  have edgeIn (x y : Space) (hx : x∈ball o δ) (hy : y∈ball o δ) (q : ℝ) (hq : q∈Icc (0:ℝ) 1) :
      edge x y q∈ball o δ :=
    convex_ball o δ hx hy (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel 1 q)
  exact edgeIn _ _ (inside ⟨u,hu,rfl⟩)
    (edgeIn _ _ (inside ⟨l,left_mem_Icc.mpr lr,rfl⟩) (inside ⟨r,right_mem_Icc.mpr lr,rfl⟩) _ frac) v hv

private theorem return_stays_clear (K : AnalyticKnot) {a b : ℝ} {T : Set Space} (ct : IsClosed T)
    (clear : Disjoint (edge (K.curve a) (K.curve b) '' Icc (0:ℝ) 1) T) :
    ∀ᶠ s in 𝓝 b, Disjoint (edge (K.curve a) (K.curve s) '' Icc (0:ℝ) 1) T := by
  have cont : Continuous (fun z : ℝ × ℝ => edge (K.curve a) (K.curve z.1) z.2) := by
    have ck := (K.analytic.contDiff (n:=1)).continuous
    unfold edge; fun_prop
  have kept : ∀ᶠ s in 𝓝 b, ∀ w∈Icc (0:ℝ) 1, edge (K.curve a) (K.curve s) w∈Tᶜ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w hw
    exact cont.continuousAt.eventually (ct.isOpen_compl.mem_nhds (Set.disjoint_left.mp clear ⟨w,hw,rfl⟩))
  filter_upwards [kept] with s h
  exact Set.disjoint_left.mpr (by rintro _ ⟨w,hw,rfl⟩; exact h w hw)

private theorem connectors_in_return_or_active {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) {o : Space} {δ : ℝ} (room : E.D.room C.i ⊆ ball o δ) :
    ∀ᶠ s in 𝓝 E.b, ∀ e, (C.physicalPath s e).trace ⊆
      edge (K.curve E.a) (K.curve s) '' Icc (0:ℝ) 1 ∪ ball o δ := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.marks,C.cylinder_in_room,small,C.feet_order] with s m cyl sk order
  let ret := edge (K.curve E.a) (K.curve s) '' Icc (0:ℝ) 1
  have conv : Convex ℝ ret := by rw [show ret=segment ℝ (K.curve E.a) (K.curve s) from (segment_eq_image ..).symm]; exact convex_segment ..
  intro e
  let P := C.physicalPath s e
  have src : P.endPoint∈ret := by
    cases e
    · exact ⟨0,by simp,by simp [P,physicalPath,edge]⟩
    · exact ⟨1,by simp,by simp [P,physicalPath,edge]⟩
  have rf : P.returnFoot∈ret := ⟨_,Ioo_subset_Icc_self (order.1 e).2,rfl⟩
  have q := m (face e)
  have rb : P.returnFoot∈ball o δ := by
    have eq : C.box s ((face e).val, crossingStrand (C.height s) (face e))=P.returnFoot := q.2.2.2
    rw [←eq]
    exact room (cyl (face e) _ (strand_in_disk sk _).le)
  have cb : P.cutFoot∈ball o δ := by
    have eq : C.box s ((face e).val,0)=P.cutFoot := q.2.2.1
    rw [←eq]
    exact room (cyl (face e) 0 (by simp))
  have ep : P.cutPoint∈ball o δ := by
    have lr := (E.D.order C.i C.site).2.1.trans (E.D.order C.i C.site).2.2.1
    apply room
    apply E.D.localArc C.i C.site
    cases e
    · exact ⟨_,left_mem_Icc.mpr lr.le,rfl⟩
    · exact ⟨_,right_mem_Icc.mpr lr.le,rfl⟩
  rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨u,hu,rfl⟩)
  · exact .inl (conv src rf (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u))
  · exact .inr (convex_ball o δ cb rb (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u))
  · exact .inr (convex_ball o δ cb ep (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u))

noncomputable def ConnectorClearance {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E) (s : ℝ) : Prop :=
  let p := C.physicalPath s
  (p false).Clear (C.sourcePieces s ∪ (p true).straight) ∧
  (p true).Clear (C.sourcePieces s ∪ (p false).trace)

noncomputable def MarkedPrivateRealization {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E)
    (s ρ : ℝ) : Prop :=
  ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)), ∃ G : GoodCut K,
    PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle s false) ∧
      H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle s true) ∧
      (∀ e (u : Time), H 1 (privateSidePoint K p e ((2-u.val)/4))=C.endCap s (face e) u) ∧
      ∀ j∈E.D.sites.erase C.i, FourSpectatorMarks C s j ρ p (H 1)

theorem source_cut_of_moving_return_heights (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1)
    (F : ℝ → ℝ → Space →L[ℝ] ℝ) (cont : ∀ j∈physicalSites K a t, ContinuousAt (fun b => F b j) t)
    (inc : ∀ j∈physicalSites K a t, 0<F t j (deriv K.curve j)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      Slide.SourceFan K E.a E.b → ∃ C : MarkedCrossingChart E,
      (∀ j∈E.D.sites.erase C.i,
        StrictMonoOn (F E.b j ∘ K.curve) (Icc (E.D.cut j).1 (E.D.cut j).2) →
        Disjoint (Cap.graphChordTrack K.curve (F E.b j) (E.D.cut j).1 (E.D.cut j).2)
        (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)) →
      ConnectorClearance C E.b → ∀ᶠ s in 𝓝 E.b, ConnectorClearance C s →
        MarkedPrivateRealization C s ρ := by
  filter_upwards [localized_spectator_windows_varying_height K turn F cont inc,physical_site_distances K turn,
    accessible_smoothing_with_four_spectator_marks K knotted turn,self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with ρ assemble apart marks rp
  change 0<ρ at rp
  obtain ⟨δ,dp,win⟩ := assemble
  obtain ⟨η,ep,cut⟩ := marks
  refine ⟨min ρ (min δ η),lt_min rp (lt_min dp ep),?_⟩
  intro i E loc fan
  have geometry := win i E (loc.mono ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨C,chart⟩ := cut i E (loc.mono ((min_le_right ..).trans (min_le_right ..))) fan
  refine ⟨C,?_⟩
  try dsimp only
  intro clear center
  have hb : E.b∈Ioo E.L E.R := ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  obtain ⟨emptyWindows,height⟩ := geometry C E.b (Ioo_subset_Icc_self hb) ∅ ∅ isClosed_empty
    (fun _ _ => Set.disjoint_empty _) (fun _ _ _ h => h.elim)
  let track j := Cap.graphChordTrack K.curve (F E.b j) (E.D.cut j).1 (E.D.cut j).2
  have close (j : ℝ) : E.D.room j ⊆ ball (K.curve j) ρ :=
    (loc.support j).trans (ball_subset_ball (min_le_left ..))
  have inBall (j) (hj : j∈E.D.sites.erase C.i) : track j ⊆ ball (K.curve j) ρ := by
    have js := Finset.mem_of_mem_erase hj
    have lr := (E.D.order j js).2.1.trans (E.D.order j js).2.2.1
    exact track_in_ball K _ lr.le (height ▸ emptyWindows.monotone j hj) ((E.D.localArc j js).trans (close j))
  have away : ∀ᶠ s in 𝓝 E.b, ∀ j∈E.D.sites.erase C.i, Disjoint (edge (K.curve E.a) (K.curve s) '' Icc (0:ℝ) 1) (track j) := by
    apply (E.D.sites.erase C.i).finite_toSet.eventually_all.mpr
    intro j hj
    have ck := (K.analytic.contDiff (n:=1)).continuous
    have comp : IsCompact (track j) := (isCompact_Icc.prod isCompact_Icc).image (by unfold edge; fun_prop)
    exact return_stays_clear K comp.isClosed (clear j hj (height ▸ emptyWindows.monotone j hj)).symm
  let T s := (C.physicalPath s false).trace ∪ (C.physicalPath s true).trace
  have off : ∀ᶠ s in 𝓝 E.b, ∀ j∈E.D.sites.erase C.i, Disjoint (track j) (T s) := by
    filter_upwards [away,connectors_in_return_or_active C (close C.i)] with s ret path
    intro j hj
    have gap := apart j ((loc.sites j).mp (Finset.mem_of_mem_erase hj)) C.i ((loc.sites C.i).mp C.site) (Finset.mem_erase.mp hj).1
    have balls : Disjoint (ball (K.curve j) ρ) (ball (K.curve C.i) ρ) := ball_disjoint_ball (by linarith)
    exact ((Set.disjoint_union_right.mpr ⟨(ret j hj).symm,balls.mono_left (inBall j hj)⟩).mono_right
      (union_subset (path false) (path true)))
  have build s (hs : s∈Icc E.L E.R) (d : ∀ j∈E.D.sites.erase C.i, Disjoint (track j) (T s))
      (h : (C.physicalPath s false).Clear (C.sourcePieces s ∪ (C.physicalPath s true).straight) ∧
        (C.physicalPath s true).Clear (C.sourcePieces s ∪ (C.physicalPath s false).trace)) :
      Nonempty (C.AccessibleSlice s ∅) := by
    obtain ⟨W,_⟩ := geometry C s hs (T s) (T s)
      ((C.physicalPath s false).trace_closed.union (C.physicalPath s true).trace_closed) d
      (fun _ _ _ hx => .inl hx)
    exact ⟨⟨by simpa using! h.1,by simpa using! h.2,by simpa [T] using! W⟩⟩
  have middle := (build E.b (Ioo_subset_Icc_self hb) off.self_of_nhds center).some
  filter_upwards [chart middle,off,isOpen_Ioo.mem_nhds hb] with s use d hs
  exact fun ready => use (build _ (Ioo_subset_Icc_self hs) d ready).some

theorem source_cut_of_central_return_clearance (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1)
    (F : ℝ → Space →L[ℝ] ℝ) (inc : ∀ j∈physicalSites K a t, 0<F j (deriv K.curve j)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      Slide.SourceFan K E.a E.b → ∃ C : MarkedCrossingChart E,
      (∀ j∈E.D.sites.erase C.i, Disjoint (Cap.graphChordTrack K.curve (F j) (E.D.cut j).1 (E.D.cut j).2)
        (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)) →
      ConnectorClearance C E.b → ∀ᶠ s in 𝓝 E.b, ConnectorClearance C s →
        MarkedPrivateRealization C s ρ := by
  filter_upwards [source_cut_of_moving_return_heights K knotted turn (fun _ => F)
    (fun _ _ => continuousAt_const) inc] with ρ construct
  obtain ⟨ε,ep,build⟩ := construct
  refine ⟨ε,ep,?_⟩
  intro i E loc fan
  obtain ⟨C,applyCut⟩ := build i E loc fan
  exact ⟨C,fun clear => applyCut (fun j hj _ => clear j hj)⟩

end
end Trefoil.OneHole.Extraction
