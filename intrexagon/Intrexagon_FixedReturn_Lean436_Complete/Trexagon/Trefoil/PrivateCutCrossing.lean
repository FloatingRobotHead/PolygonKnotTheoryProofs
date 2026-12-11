import TrexagonCompat
import Trefoil.SourceReturnCrossing
import Trefoil.PrivateSphereAtContact
import Trefoil.MarkedCornerReturn

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

private theorem corner_near_straight {X A B : Space} {U : Set Space} (op : IsOpen U)
    (side : segment ℝ A B ⊆ U) :
    ∀ᶠ h in 𝓝 (1:ℝ), cornerWithFeet X A B h h⊆U := by
  have stays (c d : ℝ → Space) (cc : Continuous c) (cd : Continuous d)
      (atOne : segment ℝ (c 1) (d 1)⊆U) : ∀ᶠ h in 𝓝 (1:ℝ), segment ℝ (c h) (d h)⊆U := by
    have cont : Continuous (fun p : ℝ × ℝ => edge (c p.1) (d p.1) p.2) := by unfold edge; fun_prop
    have all : ∀ᶠ h in 𝓝 (1:ℝ), ∀ u∈Icc (0:ℝ) 1, edge (c h) (d h) u∈U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro u hu
      exact cont.continuousAt.eventually (op.mem_nhds (atOne ((segment_eq_image ℝ _ _).ge ⟨u,hu,rfl⟩)))
    filter_upwards [all] with h active
    rintro x hx
    obtain ⟨u,hu,rfl⟩ := (segment_eq_image ℝ _ _).le hx
    exact active u hu
  have l := stays (fun _ => A) (edge X A) continuous_const (by unfold edge; fun_prop) (by simpa [edge,Set.singleton_subset_iff] using! side (left_mem_segment ℝ A B))
  have r := stays (fun _ => B) (edge X B) continuous_const (by unfold edge; fun_prop) (by simpa [edge,Set.singleton_subset_iff] using! side (right_mem_segment ℝ A B))
  have m := stays (edge X A) (edge X B) (by unfold edge; fun_prop) (by unfold edge; fun_prop) (by simpa [edge] using! side)
  filter_upwards [l,r,m] with h hl hr hm
  exact union_subset (union_subset hl hr) hm

private theorem regular_chord_of_round_patch {W : Space ≃ₜ Space} {r c : ℝ} {A B v : Space}
    (ab : B≠A) (level : ∀ u∈Icc (0:ℝ) 1, ‖W (edge A B u)‖=r ↔ u=c)
    (patch : ∀ᶠ x in 𝓝 (edge A B c), W x=x+v)
    {m : ℝ} (mp : 0<m) (points : W (edge A B c)=m • (B-A)) : TransverseChordLevel W r A B := by
  constructor
  · rintro x ⟨hx,lx⟩ y ⟨hy,ly⟩
    exact ((level x hx).mp lx).trans ((level y hy).mp ly).symm
  · intro u hu atU
    obtain rfl : u=c := (level u (Ioo_subset_Icc_self hu)).mp atU
    let X := edge A B u
    have center : X+v=m • (B-A) := patch.self_of_nhds.symm.trans points
    have nz : X+v≠0 := center ▸ smul_ne_zero mp.ne' (sub_ne_zero.mpr ab)
    have reg : ContDiffAt ℝ 1 (fun x : Space => ‖x+v‖) X := (contDiffAt_id.add contDiffAt_const).norm ℝ nz
    have der := reg.hasStrictFDerivAt_fderiv (by norm_num)
    have d := der.congr_of_eventuallyEq (patch.mono (fun x hx => congrArg norm hx.symm))
    have path : HasDerivAt (fun z : ℝ => X+z • (B-A)) (B-A) 0 := by
      simpa using! ((hasDerivAt_id (0:ℝ)).smul_const (B-A)).const_add X
    have along : HasDerivAt (fun z : ℝ => ‖(X+z • (B-A))+v‖) ‖B-A‖ 0 := by
      have linear : HasDerivAt (fun z : ℝ => (z+m)*‖B-A‖) ‖B-A‖ 0 := by
        simpa using! (((hasDerivAt_id (0:ℝ)).add_const m).mul_const ‖B-A‖)
      apply linear.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds (neg_lt_zero.mpr mp)] with z positive
      rw [show X+z • (B-A)+v=(z+m) • (B-A) by rw [add_smul,←center]; abel,
        norm_smul,Real.norm_of_nonneg (by linarith)]
    have base : HasFDerivAt (fun x : Space => ‖x+v‖) (fderiv ℝ (fun x : Space => ‖x+v‖) X) (X+(0:ℝ) • (B-A)) := by
      simpa using! der.hasFDerivAt
    have composed := base.comp_hasDerivAt (l:=fun x : Space => ‖x+v‖) (f:=fun z : ℝ => X+z • (B-A)) (0:ℝ) path
    have value := composed.unique along
    exact ⟨_,d,value ▸ (norm_pos_iff.mpr (sub_ne_zero.mpr ab)).ne'⟩

set_option maxHeartbeats 900000 in

theorem crossing_after_source_straightening {K : AnalyticKnot} {E : CrossingWindow K}
    (fan : Slide.SourceFan K E.a E.b) (noHex : ¬HasTrefoilHexagon K)
    {i : ℝ} (only : ∀ j∈E.D.sites, j=i)
    {G : GoodCut K} (raw : PrivateCut K E.a (E.D.cut i).1 (E.D.cut i).2 E.b G)
    (J : Space ≃ₜ Space)
    (ret : EqOn J id (segment ℝ (K.curve E.a) (K.curve E.b)))
    (sides : EqOn J id (segment ℝ (K.curve E.a) (K.curve (E.D.cut i).1) ∪
      segment ℝ (K.curve E.b) (K.curve (E.D.cut i).2)))
    (atSite : ∀ C : MarkedCrossingChart E,
      ∀ᶠ x in 𝓝 (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v), J x=x)
    (corners : ∀ (C : MarkedCrossingChart E) (e : Bool),
      let l := (E.D.cut C.i).1
      let r := (E.D.cut C.i).2
      let X := edge (K.curve l) (K.curve r) C.v
      EqOn J id (cornerWithFeet X (K.curve (if e then E.b else E.a)) (K.curve (if e then r else l))
        (C.radius/(if e then 1-C.w else C.w)) (C.radius/(if e then 1-C.v else C.v))))
    (clear : ∀ v∈Ioo (0:ℝ) 1, ∀ w∈Ioo (0:ℝ) 1,
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      let X := edge (K.curve l) (K.curve r) v
      X=edge (K.curve E.a) (K.curve E.b) w → ∀ h∈Ioo (0:ℝ) 1,
        Disjoint (movingStrip X (K.curve E.a) (K.curve l) h h ∪ movingStrip X (K.curve E.b) (K.curve r) h h)
          (J '' (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b))) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t → AmbientIsotopic (E.D.family s) (E.D.family t) := by
  obtain ⟨C,aff,traces⟩ := MarkedCrossingChart.chart_circles_with_affine_center fan
  obtain rfl : i=C.i := (only C.i C.site).symm
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve l
  let Q := K.curve r
  let X := edge P Q C.v
  let S := K.curve '' Icc E.a l
  let T := K.curve '' Icc r E.b
  have crv := (K.analytic.contDiff (n:=1)).continuous
  have closed : IsClosed (S∪T) := ((isCompact_Icc.image crv).union (isCompact_Icc.image crv)).isClosed
  have ends : A∈S ∧ B∈T ∧ P∈S ∧ Q∈T := ⟨⟨_,left_mem_Icc.mpr raw.order.1.le,rfl⟩,
    ⟨_,right_mem_Icc.mpr raw.order.2.2.1.le,rfl⟩,⟨_,right_mem_Icc.mpr raw.order.1.le,rfl⟩,
    ⟨_,left_mem_Icc.mpr raw.order.2.2.1.le,rfl⟩⟩
  have frac := C.central_attachment_fractions.1
  have bounds (z : ℝ) (hz : z∈({C.v,C.w,1-C.v,1-C.w} : Set ℝ)) : 0<z :=
    (div_pos_iff_of_pos_left C.positive).mp (frac z hz).1
  have hv : C.v∈Ioo (0:ℝ) 1 := ⟨bounds _ (by simp),by linarith [bounds (1-C.v) (by simp)]⟩
  have hw : C.w∈Ioo (0:ℝ) 1 := ⟨bounds _ (by simp),by linarith [bounds (1-C.w) (by simp)]⟩
  have center : X=edge A B C.w := C.crossing
  have timeB : E.b∈Icc E.L E.R := ⟨(E.times.2.1.trans E.times.2.2.1).le,(E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ind := E.D.transverse C.i C.site E.b ⟨timeB,C.v,hv,C.w,hw,C.crossing⟩
  obtain ⟨W,ρ,tau,rp,inside,outside,unique,patch,m,mp,points⟩ := raw.round_patch_at_prescribed_contact noHex hw
  let W' := J.symm.trans W
  have jback {x : Space} (h : J x=x) : J.symm x=x := J.symm_apply_eq.mpr h.symm
  have jret (z : ℝ) (hz : z∈Icc (0:ℝ) 1) : J (edge A B z)=edge A B z :=
    ret ((segment_eq_image ℝ A B).ge ⟨z,hz,rfl⟩)
  have jgerm : ∀ᶠ x in 𝓝 X, J x=x := atSite C
  have ends' : A∈J '' (S∪T) ∧ B∈J '' (S∪T) ∧ P∈J '' (S∪T) ∧ Q∈J '' (S∪T) :=
    ⟨⟨A,.inl ends.1,ret (left_mem_segment ..)⟩,⟨B,.inr ends.2.1,ret (right_mem_segment ..)⟩,
      ⟨P,.inl ends.2.2.1,sides (.inl (right_mem_segment ..))⟩,⟨Q,.inr ends.2.2.2,sides (.inr (right_mem_segment ..))⟩⟩
  let U := W' ⁻¹' ball 0 ρ
  let V := W' ⁻¹' (closedBall 0 ρ)ᶜ
  have rev (Y Z : Space) : segment ℝ Y Z=edge Z Y '' Icc 0 1 := (segment_symm ℝ Y Z).trans (segment_eq_image ..)
  have left : segment ℝ A P⊆U := by
    intro x hx
    have eq : W' x=W x := congrArg W (jback (sides (.inl hx)))
    apply (Set.mem_preimage (f:=W') (s:=ball (0:Space) ρ)).mpr
    rw [eq]
    exact inside (.inr ((rev A P).le hx))
  have right : segment ℝ B Q⊆V := by
    intro x hx
    have eq : W' x=W x := congrArg W (jback (sides (.inr hx)))
    apply (Set.mem_preimage (f:=W') (s:=(closedBall (0:Space) ρ)ᶜ)).mpr
    rw [eq]
    exact outside (.inr ((segment_eq_image ℝ B Q).le hx))
  have near := (corner_near_straight (X:=X) (W'.continuous.isOpen_preimage _ isOpen_ball) left).and
    (corner_near_straight (X:=X) (W'.continuous.isOpen_preimage _ isClosed_closedBall.isOpen_compl) right)
  obtain ⟨h,⟨hs,ht⟩,hh⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).and
    (((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  obtain ⟨H,fix,core,germ,f,g⟩ := four_feet_preserving_return X A B P Q _ hv hw rfl center ind (J.isClosedMap _ closed)
    ends' (clear _ hv _ hw center)
    hh hh hh hh (frac C.w (by simp)) (frac C.v (by simp)) (frac (1-C.w) (by simp)) (frac (1-C.v) (by simp))
  let D := J.trans (H.symm.trans W')
  have back : ∀ᶠ x in 𝓝 X, H.symm x=x := germ.mono (fun x hx => H.symm_apply_eq.mpr hx.symm)
  have HX : H X=X := germ.self_of_nhds
  have trace (e : Bool) : C.componentTrace E.b e=C.sourceWithConnector e := by
    rw [←(C.smoothingCircles_trace.self_of_nhds.1 e).2,(traces.self_of_nhds e).1]
    dsimp only [MarkedCrossingChart.sourceWithConnector,MarkedCrossingChart.sourceWithConnectorAt,MarkedCrossingChart.connectorAlong]
    congr 3
    apply image_congr
    intro u hu; apply E.D.editedSource_retained
    intro j hj; rw [only j hj]
    cases e
    · exact fun k => not_lt_of_ge hu.2 k.1
    · exact fun k => not_lt_of_ge hu.1 k.2
  have k₀ : EqOn J id (cornerWithFeet X A P (C.radius/C.w) (C.radius/C.v)) := corners C false
  have k₁ : EqOn J id (cornerWithFeet X B Q (C.radius/(1-C.w)) (C.radius/(1-C.v))) := corners C true
  have shapes := C.sourceWithConnector_eq_corners
  have early : H '' (J '' S∪cornerWithFeet X A P h h)=J '' (C.componentTrace E.b false) := by
    rw [trace,shapes.1,image_union,image_union,EqOn.image_eq_self (fun x hx => fix (image_mono subset_union_left hx)),f,
      k₀.image_eq_self]
  have late : H '' (J '' T∪cornerWithFeet X B Q h h)=J '' (C.componentTrace E.b true) := by
    rw [trace,shapes.2,image_union,image_union,EqOn.image_eq_self (fun x hx => fix (image_mono subset_union_right hx)),g,
      k₁.image_eq_self]
  have neq : B≠A := curve_distinct_short K (raw.order.1.trans (raw.order.2.1.trans raw.order.2.2.1)) raw.order.2.2.2
  have inj := chord_parameter_injective neq.symm
  have cap : TransverseChordLevel D ρ A B := by
    refine regular_chord_of_round_patch (c:=C.w) (v:=tau) neq ?_ ?_ mp ?_
    · intro z hz
      have on : edge A B z∈H '' segment ℝ A B := core.ge ((segment_eq_image ℝ A B).ge ⟨z,hz,rfl⟩)
      obtain ⟨x,hx,hz'⟩ := on
      obtain ⟨u,hu,rfl⟩ := (segment_eq_image ℝ A B).le hx
      change H (edge A B u)=edge A B z at hz'
      change ‖W (J.symm (H.symm (J (edge A B z))))‖=ρ ↔ z=C.w
      rw [jret _ hz,←hz',H.symm_apply_apply,jback (jret _ hu),unique u hu]
      constructor
      · rintro rfl; exact inj (hz'.symm.trans (center ▸ HX))
      · rintro rfl; exact inj (H.injective (hz'.trans (center ▸ HX.symm)))
    · rw [←center] at patch ⊢
      filter_upwards [back,patch,jgerm] with x hx hy hj
      change W (J.symm (H.symm (J x)))=_
      rw [hj,hx,jback hj,hy]
    · change W (J.symm (H.symm (J (edge A B C.w))))=_
      rw [jret _ (Ioo_subset_Icc_self hw),←center,back.self_of_nhds,jback jgerm.self_of_nhds,center]; exact points
  apply crossing_of_source_return_sphere C fan aff D rp false _ _ cap.unique cap.regular
  · intro x hx
    obtain ⟨y,hy,eq⟩ := early.ge (mem_image_of_mem J hx)
    change ‖W (J.symm (H.symm (J x)))‖<ρ
    rw [←eq,H.symm_apply_apply]
    apply mem_ball_zero_iff.mp
    rcases hy with ⟨v,hv,rfl⟩|hc
    · rw [J.symm_apply_apply]; exact inside (.inl hv)
    · exact hs hc
  · change ∀ x∈C.componentTrace E.b true, ρ<‖D x‖
    intro x hx
    obtain ⟨y,hy,eq⟩ := late.ge (mem_image_of_mem J hx)
    change ρ<‖W (J.symm (H.symm (J x)))‖
    rw [←eq,H.symm_apply_apply]
    apply lt_of_not_ge
    intro le
    have out : W (J.symm y)∈(closedBall 0 ρ)ᶜ := by
      rcases hy with ⟨v,hv,rfl⟩|hc
      · rw [J.symm_apply_apply]; exact outside (.inl hv)
      · exact ht hc
    exact out (mem_closedBall_zero_iff.mpr le)

theorem crossing_of_exact_private_cut {K : AnalyticKnot} {E : CrossingWindow K}
    (fan : Slide.SourceFan K E.a E.b) (noHex : ¬HasTrefoilHexagon K)
    {i : ℝ} (only : ∀ j∈E.D.sites, j=i)
    {G : GoodCut K} (raw : PrivateCut K E.a (E.D.cut i).1 (E.D.cut i).2 E.b G)
    (clear : ∀ v∈Ioo (0:ℝ) 1, ∀ w∈Ioo (0:ℝ) 1,
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      let X := edge (K.curve l) (K.curve r) v
      X=edge (K.curve E.a) (K.curve E.b) w → ∀ h∈Ioo (0:ℝ) 1,
        Disjoint (movingStrip X (K.curve E.a) (K.curve l) h h ∪ movingStrip X (K.curve E.b) (K.curve r) h h)
          (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b)) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t → AmbientIsotopic (E.D.family s) (E.D.family t) := by
  apply crossing_after_source_straightening fan noHex only raw (Homeomorph.refl Space)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    (fun _ _ _ _ => rfl)
  simpa using! clear

end
end Trefoil.OneHole.Extraction
