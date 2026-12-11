import TrexagonCompat
import FocusSourceGeometryMotion

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

noncomputable section
set_option maxHeartbeats 1000000

theorem source_returned_pair_motion_with_chord_exterior (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {a b ca cb : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (na : ca≠0) (nb : cb≠0) {S : Set Space}
    (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ (R : ℝ) (rp : 0<R), ∃ η > (0:ℝ), ∀ C : ℝ, 0≤C →
      ∃ r > (0:ℝ), ∀ d : ℝ, |d-b|<η →
      ∀ sneg spos : ℝ, sneg<0 → 0<spos → |sneg|<r → |spos|<r →
        |sourceObservation K focus nz 2 (K.curve d-K.curve focus)|≤C*spos^4 →
        ∃ κn∈Ico (1/3:ℝ) 1, ∃ κp∈Ico (1/3:ℝ) 1,
          ∃ J : Time → Space ≃ₜ Space,
            Continuous (fun v : Time × Space => J v.1 v.2) ∧
            Continuous (fun v : Time × Space => (J v.1).symm v.2) ∧
            (∀ x, J 0 x=x) ∧
            (∀ t x, x∈S → J t x=x) ∧
            (∀ t x, 1≤‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖ → J t x=x) ∧
            (∀ t v, v∈Icc (0:ℝ) κn →
              J t (edge (K.curve a) (K.curve (focus+sneg)) v)=
                edge (K.curve a) (K.curve (focus+sneg)) v) ∧
            (∀ t v, v∈Icc (0:ℝ) κp →
              J t (edge (K.curve d) (K.curve (focus+spos)) v)=
                edge (K.curve d) (K.curve (focus+spos)) v) ∧
            (∀ t x,
              0≤(sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*sneg))*
                (sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*spos)) →
              J t x=x) ∧
            (∀ t,
              J t (sourceReturnedArc K focus a sneg κn 0)=sourceReturnedArc K focus a sneg κn 0 ∧
              J t (sourceReturnedArc K focus a sneg κn 1)=sourceReturnedArc K focus a sneg κn 1 ∧
              J t (sourceReturnedArc K focus d spos κp 0)=sourceReturnedArc K focus d spos κp 0 ∧
              J t (sourceReturnedArc K focus d spos κp 1)=sourceReturnedArc K focus d spos κp 1) ∧
            J 1 '' range (sourceReturnedArc K focus a sneg κn)=
              range (sourceReturnedReference K focus a sneg κn nz R rp.ne') ∧
            J 1 '' range (sourceReturnedArc K focus d spos κp)=
              range (sourceReturnedReference K focus d spos κp nz R rp.ne') := by
  obtain ⟨R,rp,H,hp,cylinder⟩ := source_common_cylinder K focus nz left right na nb compact miss
  obtain ⟨largeA,_,remote,moving⟩ := cylinder rp.ne'
  obtain ⟨η,ηpos,endpointWindow⟩ := Metric.eventually_nhds_iff.mp moving
  refine ⟨R,rp,η,ηpos,?_⟩
  intro C Cnon
  obtain ⟨rd,rdpos,disk⟩ := source_returned_disk_geometry K focus nz R rp.ne'
  let z := sourceCoordinate K focus nz 2
  obtain ⟨e,rc,unit,rcpos,cubic⟩ := cubic_returned_pair_relative_motion
    (sourceCoordinate_analytic K focus nz 2 0) (sourceCoordinate_orders K focus nz).2.2
      Cnon (by norm_num : (0:ℝ)<1/3)
  have cz : Continuous z := continuous_iff_continuousAt.mpr
    (fun s => (sourceCoordinate_analytic K focus nz 2 s).continuousAt)
  have hclose : ∀ᶠ s in 𝓝 (0:ℝ), |z (2*s)|<H :=
    ((cz.comp (continuous_const.mul continuous_id)).abs.continuousAt.tendsto).eventually_lt_const
      (by simpa [z] using! hp)
  obtain ⟨rh,rhpos,heights⟩ := Metric.eventually_nhds_iff.mp hclose
  let r := min rc (min rd rh)
  have rpos : 0<r := lt_min rcpos (lt_min rdpos rhpos)
  have smallC {s : ℝ} (hs : |s|<r) : |s|<rc := hs.trans_le (min_le_left ..)
  have smallD {s : ℝ} (hs : |s|<r) : |s|<rd :=
    hs.trans_le ((min_le_right ..).trans (min_le_left ..))
  have smallH {s : ℝ} (hs : |s|<r) : |z (2*s)|<H := by
    apply heights
    simpa only [Real.dist_eq,sub_zero] using!
      hs.trans_le ((min_le_right ..).trans (min_le_right ..))
  have aHeight : sourceObservation K focus nz 2 (K.curve a-K.curve focus)=0 := by
    have eq := congrArg Prod.fst (source_tangent_line_coordinates K focus nz R rp.ne' ca)
    rw [←left] at eq
    exact eq
  have absE : |e|=1 := by rcases unit with rfl|rfl <;> norm_num
  refine ⟨r,rpos,?_⟩
  intro d close
  have largeD := endpointWindow (by simpa only [Real.dist_eq] using! close)
  intro sneg spos sn sp smalln smallp outerHeight
  obtain ⟨κn,kn,_,prefixN,pnall,pnin⟩ := disk a sneg (smallD smalln) (by linarith)
  obtain ⟨κp,kp,_,prefixP,ppall,ppin⟩ := disk d spos (smallD smallp) largeD
  let pn := sourceReturnedTransverse K focus a sneg κn nz R rp.ne'
  let pp := sourceReturnedTransverse K focus d spos κp nz R rp.ne'
  have unBound : |e*sourceObservation K focus nz 2 (K.curve a-K.curve focus)|≤C*sneg^4 := by
    rw [aHeight,mul_zero,abs_zero]
    exact mul_nonneg Cnon (by positivity)
  have upBound : |e*sourceObservation K focus nz 2 (K.curve d-K.curve focus)|≤C*spos^4 := by
    rw [abs_mul,absE,one_mul]
    exact outerHeight
  have analytic := cubic κn kn κp kp sneg spos sn sp (smallC smalln) (smallC smallp)
    (e*sourceObservation K focus nz 2 (K.curve a-K.curve focus))
    (e*sourceObservation K focus nz 2 (K.curve d-K.curve focus))
    0 0 unBound upBound le_rfl le_rfl pn pp (pnall 0) (pnall 1) (ppall 0) (ppall 1)
    (fun u h0 _ => pnin u h0) (fun u h0 _ => ppin u h0)
  simp only [zero_mul,add_zero] at analytic
  obtain ⟨_,_,_,_,M,_,ends,imageN,imageP⟩ := analytic
  let Fn := sourceReturnedOrientedHeight K focus a sneg κn nz e
  let Fp := sourceReturnedOrientedHeight K focus d spos κp nz e
  change ∀ t,
    M.map t (commonHeightArc Fn sneg pn 0)=commonHeightArc Fn sneg pn 0 ∧
    M.map t (commonHeightArc Fn sneg pn 1)=commonHeightArc Fn sneg pn 1 ∧
    M.map t (commonHeightArc Fp spos pp 0)=commonHeightArc Fp spos pp 0 ∧
    M.map t (commonHeightArc Fp spos pp 1)=commonHeightArc Fp spos pp 1 at ends
  change M.map 1 '' range (commonHeightArc Fn sneg pn)=
    range (commonHeightReference Fn sneg pn) at imageN
  change M.map 1 '' range (commonHeightArc Fp spos pp)=
    range (commonHeightReference Fp spos pp) at imageP
  let E := sourceOrientedHeightChart K focus nz R rp.ne' e unit
  let J (t : Time) : Space ≃ₜ Space := E.symm.trans ((M.map t).trans E)
  have evaluate (t : Time) (x : Space) : J t x=E (M.map t (E.symm x)) := rfl
  have cf : Continuous (fun v : Time × Space => J v.1 v.2) :=
    E.continuous.comp (M.continuous_map.comp
      (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  have ci : Continuous (fun v : Time × Space => (J v.1).symm v.2) :=
    E.continuous.comp (M.continuous_symm.comp
      (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  have sourceN (u : Time) : E (commonHeightArc Fn sneg pn u)=sourceReturnedArc K focus a sneg κn u :=
    source_oriented_returned_in_chart K focus a κn nz R rp.ne' sn.ne e unit u
  have sourceP (u : Time) : E (commonHeightArc Fp spos pp u)=sourceReturnedArc K focus d spos κp u :=
    source_oriented_returned_in_chart K focus d κp nz R rp.ne' sp.ne' e unit u
  have referenceN (u : Time) : E (commonHeightReference Fn sneg pn u)=
      sourceReturnedReference K focus a sneg κn nz R rp.ne' u :=
    source_oriented_reference_in_chart K focus a κn nz R rp.ne' sn.ne e unit u
  have referenceP (u : Time) : E (commonHeightReference Fp spos pp u)=
      sourceReturnedReference K focus d spos κp nz R rp.ne' u :=
    source_oriented_reference_in_chart K focus d κp nz R rp.ne' sp.ne' e unit u
  have low : Fn 2/sneg=e*z (2*sneg) := by
    simpa only [Fn,z,show 2*((1:Time):ℝ)=2 by norm_num,
      sourceReturnedArc_one,sourceAffineCoordinates_source] using
      sourceReturnedOrientedHeight_source K focus a κn nz R rp.ne' sn.ne e (1:Time)
  have high : Fp 2/spos=e*z (2*spos) := by
    simpa only [Fp,z,show 2*((1:Time):ℝ)=2 by norm_num,
      sourceReturnedArc_one,sourceAffineCoordinates_source] using
      sourceReturnedOrientedHeight_source K focus d κp nz R rp.ne' sp.ne' e (1:Time)
  have lowBound : |Fn 2/sneg|<H := by rw [low,abs_mul,absE,one_mul]; exact smallH smalln
  have highBound : |Fp 2/spos|<H := by rw [high,abs_mul,absE,one_mul]; exact smallH smallp
  have radialFixed (t : Time) (x : Space)
      (radial : 1≤‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖) : J t x=x := by
    have fixed := M.exterior t (E.symm x) (Or.inr radial)
    rw [evaluate,fixed,E.apply_symm_apply]
  have heightFixed (t : Time) (x : Space)
      (product : 0≤(sourceObservation K focus nz 2 (x-K.curve focus)-z (2*sneg))*
        (sourceObservation K focus nz 2 (x-K.curve focus)-z (2*spos))) : J t x=x := by
    have outside : (E.symm x).1∉Ioo (Fn 2/sneg) (Fp 2/spos) := by
      intro inside
      rw [low,high] at inside
      have station : e*sourceObservation K focus nz 2 (x-K.curve focus)∈
          Ioo (e*z (2*sneg)) (e*z (2*spos)) := by
        simpa only [E,sourceOrientedHeightChart_symm,sourceAffineCoordinates_apply] using! inside
      have negative := mul_neg_of_pos_of_neg (sub_pos.mpr station.1) (sub_neg.mpr station.2)
      have same :
          (e*sourceObservation K focus nz 2 (x-K.curve focus)-e*z (2*sneg))*
            (e*sourceObservation K focus nz 2 (x-K.curve focus)-e*z (2*spos)) =
          (sourceObservation K focus nz 2 (x-K.curve focus)-z (2*sneg))*
            (sourceObservation K focus nz 2 (x-K.curve focus)-z (2*spos)) := by
        rcases unit with rfl|rfl <;> ring
      rw [same] at negative
      exact not_lt_of_ge product negative
    have fixed := M.exterior t (E.symm x) (Or.inl (by
      simpa only [Fn,Fp,sourceReturnedOrientedHeight,zero_mul,add_zero] using! outside))
    rw [evaluate,fixed,E.apply_symm_apply]
  have remoteFixed (t : Time) (x : Space) (hx : x∈S) : J t x=x := by
    rcases remote x hx with height|radial
    · have absheight : |(E.symm x).1|=|(sourceAffineCoordinates K focus nz R rp.ne' x).1| := by
        rw [sourceOrientedHeightChart_symm,abs_mul,absE,one_mul]
      have outside : (E.symm x).1∉Ioo (Fn 2/sneg) (Fp 2/spos) := by
        intro inside
        have less : |(E.symm x).1|<H := abs_lt.mpr
          ⟨(abs_lt.mp lowBound).1.trans inside.1,inside.2.trans (abs_lt.mp highBound).2⟩
        rw [absheight] at less
        exact not_lt_of_ge height less
      have fixed := M.exterior t (E.symm x) (Or.inl (by
        simpa only [Fn,Fp,sourceReturnedOrientedHeight,zero_mul,add_zero] using! outside))
      rw [evaluate,fixed,E.apply_symm_apply]
    · exact radialFixed t x radial
  have endpoint (t : Time) (q : HeightSpace) (fixed : M.map t q=q) : J t (E q)=E q := by
    rw [evaluate,E.symm_apply_apply,fixed]
  have images (U : Set HeightSpace) : J 1 '' (E '' U)=E '' (M.map 1 '' U) := by
    rw [image_image,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,evaluate,E.symm_apply_apply]
  have sourceRangeN : E '' range (commonHeightArc Fn sneg pn)=range (sourceReturnedArc K focus a sneg κn) := by
    rw [←range_comp]
    exact congrArg range (funext sourceN)
  have sourceRangeP : E '' range (commonHeightArc Fp spos pp)=range (sourceReturnedArc K focus d spos κp) := by
    rw [←range_comp]
    exact congrArg range (funext sourceP)
  have referenceRangeN : E '' range (commonHeightReference Fn sneg pn)=
      range (sourceReturnedReference K focus a sneg κn nz R rp.ne') := by
    rw [←range_comp]
    exact congrArg range (funext referenceN)
  have referenceRangeP : E '' range (commonHeightReference Fp spos pp)=
      range (sourceReturnedReference K focus d spos κp nz R rp.ne') := by
    rw [←range_comp]
    exact congrArg range (funext referenceP)
  refine ⟨κn,kn,κp,kp,J,cf,ci,?_,remoteFixed,radialFixed,
    (fun t v hv => radialFixed t _ (prefixN v hv)),
    (fun t v hv => radialFixed t _ (prefixP v hv)),heightFixed,?_,?_,?_⟩
  · intro x
    rw [evaluate,M.initial,E.apply_symm_apply]
  · intro t
    exact ⟨by simpa only [sourceN] using! endpoint t _ (ends t).1,
      by simpa only [sourceN] using! endpoint t _ (ends t).2.1,
      by simpa only [sourceP] using! endpoint t _ (ends t).2.2.1,
      by simpa only [sourceP] using! endpoint t _ (ends t).2.2.2⟩
  · rw [←sourceRangeN,images,imageN,referenceRangeN]
  · rw [←sourceRangeP,images,imageP,referenceRangeP]

theorem source_returned_pair_spatial_motion_uniform (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {a b ca cb : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (na : ca≠0) (nb : cb≠0) {S : Set Space}
    (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ (R : ℝ) (rp : 0<R), ∃ η > (0:ℝ), ∀ C : ℝ, 0≤C →
      ∃ r > (0:ℝ), ∀ d : ℝ, |d-b|<η →
      ∀ sneg spos : ℝ, sneg<0 → 0<spos → |sneg|<r → |spos|<r →
        |sourceObservation K focus nz 2 (K.curve d-K.curve focus)|≤C*spos^4 →
        ∃ κn∈Ico (1/3:ℝ) 1, ∃ κp∈Ico (1/3:ℝ) 1,
          ∃ J : Time → Space ≃ₜ Space,
            Continuous (fun v : Time × Space => J v.1 v.2) ∧
            Continuous (fun v : Time × Space => (J v.1).symm v.2) ∧
            (∀ x, J 0 x=x) ∧
            (∀ t x, x∈S → J t x=x) ∧
            (∀ t x, 1≤‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖ → J t x=x) ∧
            (∀ t x,
              0≤(sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*sneg))*
                (sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*spos)) →
              J t x=x) ∧
            (∀ t,
              J t (sourceReturnedArc K focus a sneg κn 0)=sourceReturnedArc K focus a sneg κn 0 ∧
              J t (sourceReturnedArc K focus a sneg κn 1)=sourceReturnedArc K focus a sneg κn 1 ∧
              J t (sourceReturnedArc K focus d spos κp 0)=sourceReturnedArc K focus d spos κp 0 ∧
              J t (sourceReturnedArc K focus d spos κp 1)=sourceReturnedArc K focus d spos κp 1) ∧
            J 1 '' range (sourceReturnedArc K focus a sneg κn)=
              range (sourceReturnedReference K focus a sneg κn nz R rp.ne') ∧
            J 1 '' range (sourceReturnedArc K focus d spos κp)=
              range (sourceReturnedReference K focus d spos κp nz R rp.ne') := by
  obtain ⟨R,rp,η,ηpos,uniform⟩ := source_returned_pair_motion_with_chord_exterior
    K focus nz left right na nb compact miss
  refine ⟨R,rp,η,ηpos,?_⟩
  intro C Cnon
  obtain ⟨r,rpos,motion⟩ := uniform C Cnon
  refine ⟨r,rpos,?_⟩
  intro d close sneg spos sn sp smalln smallp bound
  obtain ⟨κn,kn,κp,kp,J,cf,ci,initial,remote,radial,_,_,height,ends,imageN,imageP⟩ :=
    motion d close sneg spos sn sp smalln smallp bound
  exact ⟨κn,kn,κp,kp,J,cf,ci,initial,remote,radial,height,ends,imageN,imageP⟩

theorem source_returned_pair_spatial_motion (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {a b ca cb C : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (na : ca≠0) (nb : cb≠0) (Cnon : 0≤C) {S : Set Space}
    (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ (R : ℝ) (rp : 0<R), ∃ r > (0:ℝ), ∀ᶠ d in 𝓝 b,
      ∀ sneg spos : ℝ, sneg<0 → 0<spos → |sneg|<r → |spos|<r →
        |sourceObservation K focus nz 2 (K.curve d-K.curve focus)|≤C*spos^4 →
        ∃ κn∈Ico (1/3:ℝ) 1, ∃ κp∈Ico (1/3:ℝ) 1,
          ∃ J : Time → Space ≃ₜ Space,
            Continuous (fun v : Time × Space => J v.1 v.2) ∧
            Continuous (fun v : Time × Space => (J v.1).symm v.2) ∧
            (∀ x, J 0 x=x) ∧
            (∀ t x, x∈S → J t x=x) ∧
            (∀ t x, 1≤‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖ → J t x=x) ∧
            (∀ t x,
              0≤(sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*sneg))*
                (sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*spos)) →
              J t x=x) ∧
            (∀ t,
              J t (sourceReturnedArc K focus a sneg κn 0)=sourceReturnedArc K focus a sneg κn 0 ∧
              J t (sourceReturnedArc K focus a sneg κn 1)=sourceReturnedArc K focus a sneg κn 1 ∧
              J t (sourceReturnedArc K focus d spos κp 0)=sourceReturnedArc K focus d spos κp 0 ∧
              J t (sourceReturnedArc K focus d spos κp 1)=sourceReturnedArc K focus d spos κp 1) ∧
            J 1 '' range (sourceReturnedArc K focus a sneg κn)=
              range (sourceReturnedReference K focus a sneg κn nz R rp.ne') ∧
            J 1 '' range (sourceReturnedArc K focus d spos κp)=
              range (sourceReturnedReference K focus d spos κp nz R rp.ne') := by
  obtain ⟨R,rp,η,ηpos,uniform⟩ :=
    source_returned_pair_spatial_motion_uniform K focus nz left right na nb compact miss
  obtain ⟨r,rpos,motion⟩ := uniform C Cnon
  refine ⟨R,rp,r,rpos,?_⟩
  filter_upwards [Metric.ball_mem_nhds b ηpos] with d hd
  exact motion d (by simpa only [Metric.mem_ball,Real.dist_eq] using! hd)

end
end Trefoil.MovingFocus
