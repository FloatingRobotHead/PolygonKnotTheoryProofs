import TrexagonCompat
import FocusSourceTransverseFrame
import FocusSourceGeometryPair
import TransferProgress

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology
open Trefoil.OneHole.Extraction

noncomputable section
set_option maxHeartbeats 800000

theorem nonplanar_of_source_cut_transversality {K : AnalyticKnot} {a l r b : ℝ}
    (ind : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a]) :
    ¬LiesInPlane K := by
  rintro ⟨N,ne,plane⟩
  let v : Fin 3 → Space := ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a]
  have equal : (fun s => N (K.curve s))=fun _ : ℝ => N (K.curve 0) := funext plane
  have hd := (N.hasFDerivAt.comp_hasDerivAt b (K.analytic b trivial).differentiableAt.hasDerivAt).deriv
  change deriv (fun s => N (K.curve s)) b=N (deriv K.curve b) at hd
  rw [equal,deriv_const] at hd
  have vanish (i : Fin 3) : N (v i)=0 := by
    fin_cases i
    · exact hd.symm
    · change N (K.curve r-K.curve l)=0
      rw [map_sub,plane r,plane l,sub_self]
    · change N (K.curve b-K.curve a)=0
      rw [map_sub,plane b,plane a,sub_self]
  have ker : Submodule.span ℝ (range v)≤LinearMap.ker N.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact vanish i)
  have full : Submodule.span ℝ (range v)=⊤ := ind.span_eq_top_of_card_eq_finrank
    (by simp [finrank_euclideanSpace_fin])
  rw [full] at ker
  exact ne (ContinuousLinearMap.ext (fun x => ker (Submodule.mem_top : x∈(⊤ : Submodule ℝ Space))))

theorem original_source_cut_good_approximations_and_returned_motion_with_chord_exterior
    (K : AnalyticKnot) (focus : ℝ) (nz : torsionNumerator K focus≠0)
    {a b ca cb ε : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (caNeg : ca<0) (cbPos : 0<cb)
    (outerLateral : sourceObservation K focus nz 1 (deriv K.curve b)≠0)
    (outerTangent : sourceObservation K focus nz 2 (deriv K.curve b)=0)
    (outerCurvature : sourceObservation K focus nz 2 (deriv (deriv K.curve) b)≠0)
    (af : a<focus) (fb : focus<b) (short : b<a+1) (ep : 0<ε)
    {S : Set Space} (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ (R : ℝ) (rp : 0<R), ∃ r>(0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ d : ℝ, |d-b|<ε ∧ ∃ k : Time, ∃ w∈Ioo (0:ℝ) 1,
        (k:ℝ)∈Ioo (0:ℝ) 1 ∧
        (a<focus-h ∧ focus-h<focus+h ∧ focus+h<d ∧ d<a+1) ∧
        edge (K.curve (focus-h)) (K.curve (focus+h)) k=
          edge (K.curve a) (K.curve d) w ∧
        LinearIndependent ℝ ![deriv K.curve d,K.curve (focus+h)-K.curve (focus-h),
          K.curve d-K.curve a] ∧
        (∃ᶠ p : Marks in 𝓝 ((a,focus-h),(focus+h,d)),
          ∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G) ∧
        ∃ κn∈Ico (1/3:ℝ) 1, ∃ κp∈Ico (1/3:ℝ) 1,
          ∃ J : Time → Space ≃ₜ Space,
            Continuous (fun v : Time × Space => J v.1 v.2) ∧
            Continuous (fun v : Time × Space => (J v.1).symm v.2) ∧
            (∀ x, J 0 x=x) ∧
            (∀ t x, x∈S → J t x=x) ∧
            (∀ t x, 1≤‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖ → J t x=x) ∧
            (∀ t v, v∈Icc (0:ℝ) κn →
              J t (edge (K.curve a) (K.curve (focus-h)) v)=
                edge (K.curve a) (K.curve (focus-h)) v) ∧
            (∀ t v, v∈Icc (0:ℝ) κp →
              J t (edge (K.curve d) (K.curve (focus+h)) v)=
                edge (K.curve d) (K.curve (focus+h)) v) ∧
            (∀ t x,
              0≤(sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*(-h)))*
                (sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*h)) →
              J t x=x) ∧
            (∀ t,
              J t (sourceReturnedArc K focus a (-h) κn 0)=sourceReturnedArc K focus a (-h) κn 0 ∧
              J t (sourceReturnedArc K focus a (-h) κn 1)=sourceReturnedArc K focus a (-h) κn 1 ∧
              J t (sourceReturnedArc K focus d h κp 0)=sourceReturnedArc K focus d h κp 0 ∧
              J t (sourceReturnedArc K focus d h κp 1)=sourceReturnedArc K focus d h κp 1) ∧
            J 1 '' range (sourceReturnedArc K focus a (-h) κn)=
              range (sourceReturnedReference K focus a (-h) κn nz R rp.ne') ∧
            J 1 '' range (sourceReturnedArc K focus d h κp)=
              range (sourceReturnedReference K focus d h κp nz R rp.ne') := by
  obtain ⟨R,rp,η,ηpos,uniform⟩ := source_returned_pair_motion_with_chord_exterior
    K focus nz left right caNeg.ne cbPos.ne' compact miss
  let L := (focus-a)/2
  let H := (b-focus)/4
  let P := (a+1-b)/2
  have Lp : 0<L := by dsimp [L]; linarith
  have Hp : 0<H := by dsimp [H]; linarith
  have Pp : 0<P := by dsimp [P]; linarith
  let tolerance := min η (min ε (min H P))
  have tp : 0<tolerance := lt_min ηpos (lt_min ep (lt_min Hp Pp))
  obtain ⟨B,Bp,rc,rcpos,family⟩ := source_frame_transverse_cut_family K focus nz
    left right caNeg cbPos outerLateral outerTangent outerCurvature tp
  obtain ⟨rm,rmpos,motion⟩ := uniform B Bp.le
  refine ⟨R,rp,min rc (min rm (min L H)),lt_min rcpos (lt_min rmpos (lt_min Lp Hp)),?_⟩
  intro h hh
  have hc : h<rc := hh.2.trans_le (min_le_left ..)
  have hm : h<rm := hh.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hl : h<L := hh.2.trans_le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hhH : h<H := hh.2.trans_le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨k,τ,w,_,all⟩ := family h ⟨hh.1,hc⟩
  let zero : RegularizationStrength := ⟨0,le_rfl⟩
  obtain ⟨small,ki,wi,hit,height,ind⟩ := all zero
  have nearη : |τ zero|<η := small.trans_le (min_le_left ..)
  have nearε : |τ zero|<ε := small.trans_le ((min_le_right ..).trans (min_le_left ..))
  have nearH : |τ zero|<H := small.trans_le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have nearP : |τ zero|<P := small.trans_le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have al : a<focus-h := by dsimp [L] at hl; linarith
  have lr : focus-h<focus+h := by linarith [hh.1]
  have rd : focus+h<b+τ zero := by
    have lower := (abs_lt.mp nearH).1
    dsimp [H] at hhH lower
    linarith
  have span : b+τ zero<a+1 := by
    have upper := (abs_lt.mp nearP).2
    dsimp [P] at upper
    linarith
  have crossing : edge (K.curve (focus-h)) (K.curve (focus+h)) (k zero)=
      edge (K.curve a) (K.curve (b+τ zero)) (w zero) := by
    simpa only [zero,regularizedOriginalPoint_zero,sub_eq_add_neg] using! hit
  have transverse : LinearIndependent ℝ ![deriv K.curve (b+τ zero),
      K.curve (focus+h)-K.curve (focus-h),K.curve (b+τ zero)-K.curve a] := by
    simpa only [zero,regularizedOriginalPoint_zero,sub_eq_add_neg] using! ind
  have approximations := private_cuts_accumulate (nonplanar_of_source_cut_transversality transverse)
    al lr rd span ki wi crossing transverse
  refine ⟨b+τ zero,by simpa only [add_sub_cancel_left] using! nearε,k zero,w zero,wi,ki,
    ⟨al,lr,rd,span⟩,crossing,transverse,approximations,?_⟩
  simp only [sub_eq_add_neg]
  apply motion (b+τ zero) (by simpa only [add_sub_cancel_left] using! nearη)
    (-h) h (neg_neg_of_pos hh.1) hh.1
  · simpa only [abs_neg,abs_of_pos hh.1] using! hm
  · simpa only [abs_of_pos hh.1] using! hm
  · exact height

theorem original_source_cut_good_approximations_and_returned_motion
    (K : AnalyticKnot) (focus : ℝ) (nz : torsionNumerator K focus≠0)
    {a b ca cb ε : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (caNeg : ca<0) (cbPos : 0<cb)
    (outerLateral : sourceObservation K focus nz 1 (deriv K.curve b)≠0)
    (outerTangent : sourceObservation K focus nz 2 (deriv K.curve b)=0)
    (outerCurvature : sourceObservation K focus nz 2 (deriv (deriv K.curve) b)≠0)
    (af : a<focus) (fb : focus<b) (short : b<a+1) (ep : 0<ε)
    {S : Set Space} (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ (R : ℝ) (rp : 0<R), ∃ r>(0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ d : ℝ, |d-b|<ε ∧ ∃ k : Time, ∃ w∈Ioo (0:ℝ) 1,
        (k:ℝ)∈Ioo (0:ℝ) 1 ∧
        (a<focus-h ∧ focus-h<focus+h ∧ focus+h<d ∧ d<a+1) ∧
        edge (K.curve (focus-h)) (K.curve (focus+h)) k=
          edge (K.curve a) (K.curve d) w ∧
        LinearIndependent ℝ ![deriv K.curve d,K.curve (focus+h)-K.curve (focus-h),
          K.curve d-K.curve a] ∧
        (∃ᶠ p : Marks in 𝓝 ((a,focus-h),(focus+h,d)),
          ∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G) ∧
        ∃ κn∈Ico (1/3:ℝ) 1, ∃ κp∈Ico (1/3:ℝ) 1,
          ∃ J : Time → Space ≃ₜ Space,
            Continuous (fun v : Time × Space => J v.1 v.2) ∧
            Continuous (fun v : Time × Space => (J v.1).symm v.2) ∧
            (∀ x, J 0 x=x) ∧
            (∀ t x, x∈S → J t x=x) ∧
            (∀ t x, 1≤‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖ → J t x=x) ∧
            (∀ t x,
              0≤(sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*(-h)))*
                (sourceObservation K focus nz 2 (x-K.curve focus)-sourceCoordinate K focus nz 2 (2*h)) →
              J t x=x) ∧
            (∀ t,
              J t (sourceReturnedArc K focus a (-h) κn 0)=sourceReturnedArc K focus a (-h) κn 0 ∧
              J t (sourceReturnedArc K focus a (-h) κn 1)=sourceReturnedArc K focus a (-h) κn 1 ∧
              J t (sourceReturnedArc K focus d h κp 0)=sourceReturnedArc K focus d h κp 0 ∧
              J t (sourceReturnedArc K focus d h κp 1)=sourceReturnedArc K focus d h κp 1) ∧
            J 1 '' range (sourceReturnedArc K focus a (-h) κn)=
              range (sourceReturnedReference K focus a (-h) κn nz R rp.ne') ∧
            J 1 '' range (sourceReturnedArc K focus d h κp)=
              range (sourceReturnedReference K focus d h κp nz R rp.ne') := by
  obtain ⟨R,rp,r,rpos,all⟩ :=
    original_source_cut_good_approximations_and_returned_motion_with_chord_exterior
      K focus nz left right caNeg cbPos outerLateral outerTangent outerCurvature
        af fb short ep compact miss
  refine ⟨R,rp,r,rpos,?_⟩
  intro h hh
  obtain ⟨d,close,k,w,wi,ki,order,hit,ind,approx,κn,kn,κp,kp,J,
    cf,ci,initial,remote,radial,_,_,height,ends,imageN,imageP⟩ := all h hh
  exact ⟨d,close,k,w,wi,ki,order,hit,ind,approx,κn,kn,κp,kp,J,
    cf,ci,initial,remote,radial,height,ends,imageN,imageP⟩

end
end Trefoil.MovingFocus
