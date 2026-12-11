import TrexagonCompat
import Trefoil.BufferedFocusComparison
import Trefoil.AngularSiteClearance
import RestoreSectorLimits

namespace Trefoil.FocusCases
open Set Metric Filter OneHole OneHole.Extraction PhysicalWall Tangle
open scoped Topology
noncomputable section
open private stripWithSide_in_sector from RestoreSingleContact

private theorem odd_of_two_sides {f : ℝ → ℝ} {c : ℝ} (af : AnalyticAt ℝ f c)
    (left : ∀ᶠ s in 𝓝[<] c, 0<f s) (right : ∀ᶠ s in 𝓝[>] c, f s<0) :
    ∃ n : ℕ, Odd n ∧ af.order=n := by
  have finite : af.order≠⊤ := by
    intro top
    obtain ⟨s,zero,pos⟩ := (((af.order_eq_top_iff.mp top).filter_mono nhdsWithin_le_nhds).and left).exists
    exact pos.ne' zero
  lift af.order to ℕ using finite with n ord
  refine ⟨n,?_,rfl⟩
  by_contra bad
  have even := Nat.not_odd_iff_even.mp bad
  obtain ⟨g,ag,gn,fac⟩ := af.order_eq_nat_iff.mp ord.symm
  rcases lt_or_gt_of_ne gn with neg|pos
  · have sign := ag.continuousAt.eventually_lt_const neg
    obtain ⟨s,⟨h,sg⟩,op⟩ := (((fac.and sign).filter_mono nhdsWithin_le_nhds).and left).exists
    rw [h,smul_eq_mul] at op
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (even.pow_nonneg _) sg.le)) op
  · have sign := ag.continuousAt.eventually_const_lt pos
    obtain ⟨s,⟨h,sg⟩,op⟩ := (((fac.and sign).filter_mono nhdsWithin_le_nhds).and right).exists
    rw [h,smul_eq_mul] at op
    exact (not_lt_of_ge (mul_nonneg (even.pow_nonneg _) sg.le)) op

theorem FocalInteriorGeometry.active_observation {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (ha : a∈Ico (0:ℝ) 1) (span : t<a+1) (ex : Exposed K a) : SiteObservation K a t c := by
  right
  apply Slide.sourceFan_exists K ha ⟨D.apex_time.1,D.apex_time.2.trans span⟩ ex
  let Z := EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2
  let N := Z.comp (LinearMap.toContinuousLinearMap F.linear.toLinearMap)
  have obs (s) : N (K.curve s-K.curve a)=(affineKnot K F).curve s 2 := by
    have za : (affineKnot K F).curve a 2=0 := by rw [lateral_at_rail D.anchor]; rfl
    have delta : F.linear (K.curve s-K.curve a)=F (K.curve s)-F (K.curve a) := by
      rw [affine_formula F (K.curve s),affine_formula F (K.curve a),map_sub]; abel
    change (F.linear (K.curve s-K.curve a)) 2=_
    rw [delta]; change (affineKnot K F).curve s 2-(affineKnot K F).curve a 2=_
    rw [za,sub_zero]
  have shift : Tendsto (fun s : ℝ => s-c) (𝓝 c) (𝓝 0) := by
    simpa using! (continuous_sub_right c).tendsto c
  have near := shift.eventually (D.apex.germ.and (D.apex.vert_cont.eventually_lt_const D.adverse))
  apply Exists.intro N
  apply odd_of_two_sides (radial_analytic K a c N)
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s g sc
    rw [obs,←show c+(s-c)=s by ring,g.1.2]
    exact mul_pos_of_neg_of_neg (by have h : s-c<0 := sub_neg.mpr sc; exact (show Odd 3 by decide).pow_neg_iff.mpr h) g.2
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s g sc
    rw [obs,←show c+(s-c)=s by ring,g.1.2]
    exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr sc) 3) g.2

theorem labelled_sector_clearance {K : AnalyticKnot} {a t i : ℝ} (span : t<a+1)
    (site : i∈physicalSites K a t) (obs : SiteObservation K a t i) {U V : Set Space}
    (ou : IsOpen U) (ov : IsOpen V) (anchor : K.curve a∈U) (terminal : K.curve t∈V)
    (rooms : ∀ j∈physicalSites K a t, (j < i → K.curve j∈U) ∧ (i < j → K.curve j∈V)) :
    ∃ ε>0, ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow), LocalizedLoss K a t i ε E →
      Disjoint C.attachmentSectors ((K.curve '' Icc E.a (E.D.cut C.i).1 \ U) ∪
        (K.curve '' Icc (E.D.cut C.i).2 E.b \ V)) := by
  obtain ⟨r,rp,δ,dp,localFree⟩ := localized_sectors_and_sides_at_site K span obs
  let S := (K.curve '' Icc a (i-r) \ U) ∪ (K.curve '' Icc (i+r) t \ V)
  have kc := (K.analytic.contDiff (n:=1)).continuous
  have cs : IsClosed S := ((isCompact_Icc.image kc).isClosed.inter ou.isClosed_compl).union
    ((isCompact_Icc.image kc).isClosed.inter ov.isClosed_compl)
  have inj : InjOn K.curve (Icc a t) := by
    intro s hs j hj eq
    rcases lt_trichotomy s j with less|same|more
    · exact ((curve_distinct_short K less (by linarith [hs.1,hj.2]) eq.symm)).elim
    · exact same
    · exact ((curve_distinct_short K more (by linarith [hs.2,hj.1]) eq)).elim
  have cover {j} (hj : j∈Icc a t) (early : j < i → K.curve j∈U) (late : i < j → K.curve j∈V) :
      K.curve j∉S := by
    rintro (⟨⟨s,hs,eq⟩,out⟩|⟨⟨s,hs,eq⟩,out⟩)
    · have lt : s< i := by linarith [hs.2]
      have h := inj ⟨hs.1,(lt.trans site.1.2).le⟩ hj eq
      exact out (early (h ▸ lt))
    · have lt : i<s := by linarith [hs.1]
      have h := inj ⟨(site.1.1.trans lt).le,hs.2⟩ hj eq
      exact out (late (h ▸ lt))
  have at' := site.1.1.trans site.1.2
  obtain ⟨η,ep,remote⟩ := localized_sectors_avoid_remote_source K site cs.isOpen_compl
    (cover (left_mem_Icc.mpr at'.le) (fun _ => anchor) (fun h => (site.1.1.asymm h).elim))
    (cover (right_mem_Icc.mpr at'.le) (fun h => (site.1.2.asymm h).elim) (fun _ => terminal))
    (fun j hj => cover (Ioo_subset_Icc_self hj.1) (rooms j hj).1 (rooms j hj).2)
  obtain ⟨d,dpos,tailV⟩ := Metric.mem_nhds_iff.mp ((ov.preimage kc).mem_nhds terminal)
  refine ⟨min (min δ η) d,lt_min (lt_min dp ep) dpos,?_⟩
  intro E C loc
  have ac := C.active_site_eq loc
  subst i
  obtain ⟨v,hv,w,hw,hit,avoid⟩ := localFree E (loc.mono ((min_le_left ..).trans (min_le_left ..)))
  have cross := C.center_eq_of_hit hv hw hit
  have far := remote E.toCrossingWindow (loc.mono ((min_le_left ..).trans (min_le_right ..)))
    C.v (Ioo_subset_Icc_self C.event_crossing_parameters.1)
  have ord := E.D.order C.i C.site
  have ab := E.times.1.trans (E.times.2.1.trans E.times.2.2.1)
  have anchorEq : E.a=a := loc.anchor
  have insideT {s} (hs : s≤E.b) (out : K.curve s∉V) : s≤t := by
    by_contra! ts
    apply out; apply tailV
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ts)]
    have tt := E.times
    linarith only [hs,loc.bracket.2.2.2,min_le_right (min δ η) d,tt.2.2.2.1,tt.2.2.2.2.1]
  apply disjoint_left.mpr
  intro y hy block
  obtain ⟨g,hh⟩ := mem_iUnion.mp hy
  obtain ⟨h,hh⟩ := mem_iUnion.mp hh
  obtain ⟨lt,hs⟩ := mem_iUnion.mp hh
  have lost (source : y∈K.curve '' Icc E.a E.b) (bad : y∈S) : False := by
    apply disjoint_left.mp far _ ⟨source,fun no => no bad⟩
    rcases hs with h|h
    · exact Or.inl (stripWithSide_in_sector lt h)
    · exact Or.inr (stripWithSide_in_sector lt h)
  have activeFree (localS : y∈K.curve '' (Icc (C.i-r) (C.i+r) \ Ioo (E.D.cut C.i).1 (E.D.cut C.i).2)) :
      False := by
    apply disjoint_left.mp (avoid g h lt) _ localS
    rw [←cross]; exact hs
  rcases block with ⟨⟨s,ss,rfl⟩,out⟩|⟨⟨s,ss,rfl⟩,out⟩
  · have before := ss.2.trans_lt ord.2.1
    by_cases left : s≤C.i-r
    · exact lost ⟨s,⟨ss.1,ss.2.trans ((ord.2.1.trans (ord.2.2.1.trans (ord.2.2.2.trans
        (E.times.2.1.trans E.times.2.2.1)))).le)⟩,rfl⟩
        (Or.inl ⟨⟨s,⟨anchorEq ▸ ss.1,left⟩,rfl⟩,out⟩)
    · exact activeFree ⟨s,⟨⟨le_of_not_ge left,by linarith⟩,fun u => (not_lt_of_ge ss.2) u.1⟩,rfl⟩
  · have after := ord.2.2.1.trans_le ss.1
    by_cases right : C.i+r≤s
    · exact lost ⟨s,⟨(ord.1.trans (ord.2.1.trans after)).le,ss.2⟩,rfl⟩
        (Or.inr ⟨⟨s,⟨right,insideT ss.2 out⟩,rfl⟩,out⟩)
    · exact activeFree ⟨s,⟨⟨by linarith,le_of_not_ge right⟩,fun u => (not_lt_of_ge ss.1) u.2⟩,rfl⟩

theorem FocalInteriorGeometry.buffered_split_at_selected_focus
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (exposed : Exposed K a)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K)
    (site : c∈physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t c ε E) :
    ∀ ρ>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ρ E ∧ C.i=c ∧ dist (eventMarks E c) ((a,c),(c,t))<ρ ∧
      (simpleClosure K E.a (E.D.cut C.i).1 → simpleClosure K (E.D.cut C.i).2 E.b →
       Disjoint (closedArc K E.a (E.D.cut C.i).1) (closedArc K (E.D.cut C.i).2 E.b) →
       SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false)) := by
  obtain ⟨p,hp,hit,e,ep,supply⟩ :=
    D.fixed_event_protected_splittings_original ha ht exposed knotted noHex site windows
  let q := e/4
  have qp : 0<q := by dsimp [q]; positivity
  have eq : 4*q=e := by dsimp [q]; ring
  let I := Ioc p 1
  let J := Ico 0 p
  let U := thickening q (contactCenters K a t I)
  let V := thickening q (contactCenters K a t J)
  have anchor : K.curve a∈U := self_subset_thickening qp _ ⟨K.curve a-K.curve t,
    ⟨⟨1,⟨hp.2,le_rfl⟩,by simp [axis]⟩,a,left_mem_Icc.mpr ht.1.le,rfl⟩,sub_add_cancel ..⟩
  have terminal : K.curve t∈V := self_subset_thickening qp _ ⟨K.curve t-K.curve t,
    ⟨⟨0,⟨le_rfl,hp.1⟩,by simp⟩,t,right_mem_Icc.mpr ht.1.le,rfl⟩,sub_add_cancel ..⟩
  have aligned := D.aligned_original ha ht noHex
  obtain ⟨E₀,loc₀⟩ := windows (q/4) (by positivity)
  have bound := actual_spectator_rooms ha site loc₀ (le_refl (q/4)) aligned hit
  have near (M : Set ℝ) : tube K a t M (q/4) ⊆ thickening q (contactCenters K a t M) := by
    rw [tube_eq_centers M (by positivity)]
    exact cthickening_subset_thickening' qp (by linarith) _
  have rooms (j) (hj : j∈physicalSites K a t) : (j < c → K.curve j∈U) ∧ (c < j → K.curve j∈V) := by
    have live := (loc₀.sites j).mpr hj
    have ord := E₀.D.order j live
    have cen := E₀.D.localArc j live (show K.curve j∈K.curve '' Icc _ _ from
      ⟨j,⟨ord.2.1.le,ord.2.2.1.le⟩,rfl⟩)
    exact ⟨fun h => near I ((bound j live).2 h cen),fun h => near J ((bound j live).1 h cen)⟩
  obtain ⟨δ,dp,free⟩ := labelled_sector_clearance ht.2 site (D.active_observation ha ht.2 exposed)
    isOpen_thickening isOpen_thickening anchor terminal rooms
  intro ρ pos
  let d := min (min ρ δ) (q/4)
  have dpos : 0<d := lt_min (lt_min pos dp) (by positivity)
  obtain ⟨E,loc,marks,good⟩ := supply d dpos
  have sel := loc.mono (min_le_left d e)
  have anch : E.a=a := sel.anchor
  obtain ⟨C,caps⟩ := exposed_event_straight_caps E (anch.symm ▸ exposed)
  refine ⟨E,C,sel.mono ((min_le_left ..).trans (min_le_left ..)),C.active_site_eq sel,marks.trans_le ((min_le_left ..).trans (min_le_left ..)),?_⟩
  intro early late apart
  apply split_of_buffered_incidence C caps ha site sel qp
    (lt_of_le_of_lt (min_le_right ..) (by linarith)) dpos.le aligned hit _ noHex
  · rw [eq]
    exact good.mono (fun _ h => ⟨h.1,h.2.1⟩)
  · exact ⟨early,late,apart,free E C (sel.mono ((min_le_left ..).trans (min_le_right ..)))⟩
  · exact fun flat => knotted (planar_unknot K flat)

end
end Trefoil.FocusCases
