import TrexagonCompat
import Trefoil.FourMarkedSmoothing
import RestoreEndpointSectors

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private finite_physicalSites from PhysicalEventApproximation
open private monotone_window from RestoreEndpointSectors

private theorem local_height_window (K : AnalyticKnot) {a t j : ℝ}
    (turn : t<a+1) (site : j∈physicalSites K a t)
    (F : ℝ → Space →L[ℝ] ℝ) (cont : ContinuousAt F t) (inc : 0<F t (deriv K.curve j)) :
    ∃ r>0, (∀ᶠ b in 𝓝 t, StrictMonoOn (F b ∘ K.curve) (Icc (j-r) (j+r))) ∧
      ∃ d>0, ∀ u∈Icc a (a+1), dist (K.curve u) (K.curve j)<d → u∈Icc (j-r) (j+r) := by
  have ck := K.analytic.contDiff (n:=1)
  have cf : ContinuousAt (fun p : ℝ × ℝ => F p.1) (t,j) :=
    cont.comp continuous_fst.continuousAt
  have cv : Continuous (fun p : ℝ × ℝ => deriv K.curve p.2) :=
    (ck.continuous_deriv le_rfl).comp continuous_snd
  have eval : Continuous (fun q : (Space →L[ℝ] ℝ) × Space => q.1 q.2) :=
    isBoundedBilinearMap_apply.continuous
  have c : ContinuousAt (fun p : ℝ × ℝ => F p.1 (deriv K.curve p.2)) (t,j) :=
    eval.continuousAt.comp (cf.prodMk cv.continuousAt)
  obtain ⟨δ,dp,positive⟩ := Metric.mem_nhds_iff.mp (continuousAt_const.eventually_lt c inc)
  let r := δ/2
  have rp : 0<r := half_pos dp
  have mono : ∀ᶠ b in 𝓝 t, StrictMonoOn (F b ∘ K.curve) (Icc (j-r) (j+r)) := by
    filter_upwards [ball_mem_nhds t dp] with b near
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) ((F b).continuous.comp ck.continuous).continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [((F b).hasFDerivAt.comp_hasDerivAt u (K.analytic u trivial).differentiableAt.hasDerivAt).deriv]
    apply positive (show (b,u)∈ball (t,j) δ from ?_)
    change max (dist b t) (dist u j)<δ
    refine max_lt near ?_
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hu.1,hu.2,show r=δ/2 from rfl]
  let T := K.curve '' (Icc a (a+1) \ Ioo (j-r) (j+r))
  have comp : IsCompact T := (isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image
    (K.analytic.contDiff (n:=1)).continuous
  have miss : K.curve j∉T := by
    rintro ⟨u,hu,eq⟩
    rcases lt_trichotomy u j with h|h|h
    · exact (curve_distinct_short K h (by linarith [hu.1.1,site.1.2])).symm eq
    · exact hu.2 (h ▸ ⟨sub_lt_self _ rp,lt_add_of_pos_right _ rp⟩)
    · exact curve_distinct_short K h (by linarith [hu.1.2,site.1.1]) eq
  obtain ⟨d,dp,apart⟩ := Metric.mem_nhds_iff.mp (comp.isClosed.isOpen_compl.mem_nhds miss)
  refine ⟨r,rp,mono,d,dp,?_⟩
  intro u hu near
  apply Ioo_subset_Icc_self
  exact Classical.byContradiction (fun out =>
    apart (show K.curve u∈ball (K.curve j) d from near) ⟨u,⟨hu,out⟩,rfl⟩)

theorem physical_site_distances (K : AnalyticKnot) {a t : ℝ} (turn : t<a+1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j∈physicalSites K a t, ∀ k∈physicalSites K a t, j≠k →
      4*ρ<dist (K.curve j) (K.curve k) := by
  classical
  let S := physicalSites K a t
  have fin : S.Finite := finite_physicalSites K a t
  apply fin.eventually_all.mpr
  intro j hj
  apply fin.eventually_all.mpr
  intro k hk
  by_cases eq : j=k
  · exact Eventually.of_forall (fun _ ne => (ne eq).elim)
  have ne : K.curve j≠K.curve k := by
    rcases lt_or_gt_of_ne eq with h|h
    · exact (curve_distinct_short K h (by linarith [hj.1.1,hk.1.2])).symm
    · exact curve_distinct_short K h (by linarith [hj.1.2,hk.1.1])
  filter_upwards [(eventually_lt_nhds (div_pos (dist_pos.mpr ne) (by norm_num : (0:ℝ)<4))).filter_mono nhdsWithin_le_nhds] with ρ bound
  exact fun _ => by linarith

theorem localized_spectator_windows_varying_height (K : AnalyticKnot) {a t : ℝ} (turn : t<a+1)
    (F : ℝ → ℝ → Space →L[ℝ] ℝ) (cont : ∀ j∈physicalSites K a t, ContinuousAt (fun b => F b j) t)
    (inc : ∀ j∈physicalSites K a t, 0<F t j (deriv K.curve j)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∀ (C : MarkedCrossingChart E) (s : ℝ), s∈Icc E.L E.R → ∀ B T : Set Space, IsClosed T →
      (∀ j∈E.D.sites.erase C.i, Disjoint (Cap.graphChordTrack K.curve (F E.b j) (E.D.cut j).1 (E.D.cut j).2) T) →
      (∀ j∈E.D.sites.erase C.i, ∀ x∈B, x∈T ∨ 2*ρ≤dist x (K.curve j) ∨
        F E.b j x≤F E.b j (K.curve (E.D.cut j).1) ∨ F E.b j (K.curve (E.D.cut j).2)≤F E.b j x) →
      ∃ W : C.SpectatorWindows s B, W.height=F E.b := by
  classical
  let S := physicalSites K a t
  have fin : S.Finite := finite_physicalSites K a t
  have apart := physical_site_distances K turn
  have charts : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j∈S, ∃ r>0,
      (∀ᶠ b in 𝓝 t, StrictMonoOn (F b j ∘ K.curve) (Icc (j-r) (j+r))) ∧
      ∀ u∈Icc a (a+1), dist (K.curve u) (K.curve j)<2*ρ → u∈Icc (j-r) (j+r) := by
    apply fin.eventually_all.mpr
    intro j hj
    obtain ⟨r,rp,mono,d,dp,all⟩ := local_height_window K turn hj _ (cont _ hj) (inc _ hj)
    filter_upwards [(eventually_lt_nhds (half_pos dp)).filter_mono nhdsWithin_le_nhds] with ρ small
    exact ⟨r,rp,mono,fun u hu inside => all _ hu (by linarith)⟩
  filter_upwards [apart,charts,self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with ρ sep height rp
  change 0<ρ at rp
  have common : ∀ᶠ b in 𝓝 t, ∀ j∈S, ∃ r>0, StrictMonoOn (F b j ∘ K.curve) (Icc (j-r) (j+r)) ∧
      ∀ u∈Icc a (a+1), dist (K.curve u) (K.curve j)<2*ρ → u∈Icc (j-r) (j+r) := by
    apply fin.eventually_all.mpr
    intro j hj
    obtain ⟨r,rr,mon,source⟩ := height j hj
    exact mon.mono (fun b m => ⟨r,rr,m,source⟩)
  obtain ⟨η,ηp,time⟩ := Metric.mem_nhds_iff.mp common
  refine ⟨min (ρ/4) η,lt_min (by positivity) ηp,?_⟩
  intro i E loc C s hs B T closed off clear
  have closeTime : E.b∈ball t η := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    have lb := E.times.2.1.trans E.times.2.2.1
    have br := E.times.2.2.2.1.trans E.times.2.2.2.2.1
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2,min_le_right (ρ/4) η]
  have localRoom (j) := (loc.support j).trans (ball_subset_ball (min_le_left (ρ/4) η))
  have member {j : ℝ} (hj : j∈E.D.sites.erase C.i) := (loc.sites j).mp (Finset.mem_of_mem_erase hj)
  have front := E.times.1
  have back := E.times.2.2.2.2.2
  have period (u : ℝ) (hu : u∈Icc E.a E.R) : u∈Icc a (a+1) := by
    rw [←loc.anchor]; exact ⟨hu.1,hu.2.trans back.le⟩
  have data (j) (hj : j∈E.D.sites.erase C.i) : ∃ r>0,
      StrictMonoOn (F E.b j ∘ K.curve) (Icc (j-r) (j+r)) ∧
      (∀ u∈Icc a (a+1), dist (K.curve u) (K.curve j)<2*ρ → u∈Icc (j-r) (j+r)) ∧
      Icc (E.D.cut j).1 (E.D.cut j).2 ⊆ Icc (j-r) (j+r) := by
    obtain ⟨r,rr,mono,domain⟩ := time closeTime j (member hj)
    refine ⟨r,rr,mono,domain,?_⟩
    intro u hu
    have hj' := Finset.mem_of_mem_erase hj
    obtain ⟨al,_,_,rL⟩ := E.D.order j hj'
    have close := localRoom j (E.D.localArc j hj' ⟨u,hu,rfl⟩)
    exact domain _ (period _ ⟨al.le.trans hu.1,hu.2.trans (rL.le.trans (hs.1.trans hs.2))⟩)
      (lt_trans (show dist (K.curve u) (K.curve j)<ρ/4 from close) (by linarith))
  refine ⟨⟨F E.b,fun _ => ρ,fun _ _ => rp,?_,?_,?_,T,closed,off,?_⟩,rfl⟩
  · intro j hj; obtain ⟨_,_,mono,_,sub⟩ := data _ hj
    exact mono.mono sub
  · intro j hj x hx
    exact ball_subset_closedBall (localRoom j (E.D.localArc j (Finset.mem_of_mem_erase hj) hx))
  · intro j hj k hk ne
    apply Set.disjoint_left.mpr
    intro x xj xk
    have d := sep j (member hj) k (member hk) ne
    have tri := dist_triangle_left (K.curve j) (K.curve k) x
    linarith [mem_ball.mp xj,mem_ball.mp xk,dist_comm x (K.curve j),dist_comm x (K.curve k)]
  · rintro j hj x (b|⟨u,hu,rfl⟩)
    · exact clear j hj x b
    right
    by_cases far : 2*ρ≤dist (K.curve u) (K.curve j)
    · exact .inl far
    obtain ⟨r,_,mono,domain,sub⟩ := data j hj
    have inside := domain u (period _ ⟨hu.1.1,hu.1.2.trans hs.2⟩) (lt_of_not_ge far)
    have js := Finset.mem_of_mem_erase hj
    have between := E.D.order j js
    have lr := (between.2.1.trans between.2.2.1).le
    right
    rcases le_or_gt u (E.D.cut j).1 with l|l
    · exact .inl (mono.monotoneOn inside (sub (left_mem_Icc.mpr lr)) l)
    · exact .inr (mono.monotoneOn (sub (right_mem_Icc.mpr lr)) inside
        (le_of_not_gt (fun h => hu.2 j js ⟨l,h⟩)))

theorem localized_spectator_windows_off_track (K : AnalyticKnot) {a t : ℝ} (turn : t<a+1)
    (F : ℝ → Space →L[ℝ] ℝ) (inc : ∀ j∈physicalSites K a t, 0<F j (deriv K.curve j)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∀ (C : MarkedCrossingChart E) (s : ℝ), s∈Icc E.L E.R → ∀ B T : Set Space, IsClosed T →
      (∀ j∈E.D.sites.erase C.i, Disjoint (Cap.graphChordTrack K.curve (F j) (E.D.cut j).1 (E.D.cut j).2) T) →
      (∀ j∈E.D.sites.erase C.i, ∀ x∈B, x∈T ∨ 2*ρ≤dist x (K.curve j) ∨
        F j x≤F j (K.curve (E.D.cut j).1) ∨ F j (K.curve (E.D.cut j).2)≤F j x) →
      ∃ W : C.SpectatorWindows s B, W.height=F :=
  localized_spectator_windows_varying_height K turn (fun _ => F)
    (fun _ _ => continuousAt_const) inc

theorem localized_spectator_height_windows (K : AnalyticKnot) {a t : ℝ} (turn : t<a+1)
    (F : ℝ → Space →L[ℝ] ℝ) (inc : ∀ j∈physicalSites K a t, 0<F j (deriv K.curve j)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∀ (C : MarkedCrossingChart E) (s : ℝ), s∈Icc E.L E.R → ∀ B : Set Space,
      (∀ j∈E.D.sites.erase C.i, ∀ x∈B, 2*ρ≤dist x (K.curve j) ∨
        F j x≤F j (K.curve (E.D.cut j).1) ∨ F j (K.curve (E.D.cut j).2)≤F j x) →
      Nonempty (C.SpectatorWindows s B) := by
  filter_upwards [localized_spectator_windows_off_track K turn F inc] with ρ make
  obtain ⟨ε,ep,use⟩ := make
  refine ⟨ε,ep,?_⟩
  intro i E loss C s hs B safe
  obtain ⟨W,_⟩ := use i E loss C s hs B ∅ isClosed_empty
    (fun _ _ => Set.disjoint_empty _) (fun j hj x hx => .inr (safe j hj x hx))
  exact ⟨W⟩

theorem source_cut_with_spectator_heights (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1)
    (F : ℝ → Space →L[ℝ] ℝ) (inc : ∀ j∈physicalSites K a t, 0<F j (deriv K.curve j)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      Slide.SourceFan K E.a E.b → ∃ C : MarkedCrossingChart E,
      let access (s : ℝ) :=
        let p := C.physicalPath s
        (p false).Clear (C.sourcePieces s ∪ (p true).straight) ∧
        (p true).Clear (C.sourcePieces s ∪ (p false).trace) ∧
        ∀ j∈E.D.sites.erase C.i, ∀ x∈(p false).trace ∪ (p true).trace,
          2*ρ≤dist x (K.curve j) ∨ F j x≤F j (K.curve (E.D.cut j).1) ∨
            F j (K.curve (E.D.cut j).2)≤F j x
      access E.b → ∀ᶠ s in 𝓝 E.b, access s →
        ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)), ∃ G : GoodCut K,
          PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
          ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
            Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
            H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle s false) ∧
            H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle s true) ∧
            (∀ e (u : Time), H 1 (privateSidePoint K p e ((2-u.val)/4))=
              C.endCap s (MarkedCrossingChart.face e) u) ∧
            ∀ j∈E.D.sites.erase C.i, FourSpectatorMarks C s j ρ p (H 1) := by
  filter_upwards [localized_spectator_height_windows K turn F inc,
    accessible_smoothing_with_four_spectator_marks K knotted turn] with ρ windows marks
  obtain ⟨δ,dp,win⟩ := windows
  obtain ⟨η,ep,cut⟩ := marks
  refine ⟨min δ η,lt_min dp ep,?_⟩
  intro i E loc fan
  obtain ⟨C,chart⟩ := cut i E (loc.mono (min_le_right ..)) fan
  refine ⟨C,?_⟩
  dsimp only
  intro mid
  have build (s : ℝ) (hs : s∈Icc E.L E.R)
      (early : (C.physicalPath s false).Clear (C.sourcePieces s ∪ (C.physicalPath s true).straight))
      (late : (C.physicalPath s true).Clear (C.sourcePieces s ∪ (C.physicalPath s false).trace))
      (slab : ∀ j∈E.D.sites.erase C.i, ∀ x∈(C.physicalPath s false).trace ∪ (C.physicalPath s true).trace,
        2*ρ≤dist x (K.curve j) ∨ F j x≤F j (K.curve (E.D.cut j).1) ∨
          F j (K.curve (E.D.cut j).2)≤F j x) : C.AccessibleSlice s ∅ := by
    let W := Classical.choice (win i E (loc.mono (min_le_left ..)) C s hs _ slab)
    exact ⟨by simpa using! early,by simpa using! late,by simpa using! W⟩
  have hb : E.b∈Ioo E.L E.R := ⟨E.times.2.1.trans E.times.2.2.1,
    E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  filter_upwards [chart (build _ (Ioo_subset_Icc_self hb) mid.1 mid.2.1 mid.2.2),isOpen_Ioo.mem_nhds hb] with s ready hs
  intro ok
  exact ready (build _ (Ioo_subset_Icc_self hs) ok.1 ok.2.1 ok.2.2)

end
end Trefoil.OneHole.Extraction
