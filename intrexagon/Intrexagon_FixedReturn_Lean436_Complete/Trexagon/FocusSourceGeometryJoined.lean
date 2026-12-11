import TrexagonCompat
import FocusSourceGeometryScreen
import FocusSourceGeometryPair

namespace Trefoil.MovingFocus
open Set

noncomputable section
set_option maxHeartbeats 600000

theorem source_cut_family_with_returned_pair_motion (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {a b ca cb ε : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (caNeg : ca<0) (cbPos : 0<cb)
    (outerLateral : sourceObservation K focus nz 1 (deriv K.curve b)≠0)
    (outerTangent : sourceObservation K focus nz 2 (deriv K.curve b)=0)
    (outerCurvature : sourceObservation K focus nz 2 (deriv (deriv K.curve) b)≠0)
    (ep : 0<ε) {S : Set Space} (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ (R : ℝ) (rp : 0<R), ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ τ w : C(RegularizationStrength,ℝ),
        Continuous (fun δ => K.curve (b+τ δ)) ∧
        ∀ δ : RegularizationStrength,
          |τ δ|<ε ∧ (k δ:ℝ)∈Ioo (0:ℝ) 1 ∧ w δ∈Ioo (0:ℝ) 1 ∧
          edge (regularizedOriginalPoint K (sourceCutFrame K focus nz) focus (-h) δ)
            (regularizedOriginalPoint K (sourceCutFrame K focus nz) focus h δ) (k δ)=
            edge (K.curve a) (K.curve (b+τ δ)) (w δ) ∧
          |sourceObservation K focus nz 2 (K.curve (b+τ δ)-K.curve focus)|≤B*h^4 ∧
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
                J t (sourceReturnedArc K focus (b+τ δ) h κp 0)=sourceReturnedArc K focus (b+τ δ) h κp 0 ∧
                J t (sourceReturnedArc K focus (b+τ δ) h κp 1)=sourceReturnedArc K focus (b+τ δ) h κp 1) ∧
              J 1 '' range (sourceReturnedArc K focus a (-h) κn)=
                range (sourceReturnedReference K focus a (-h) κn nz R rp.ne') ∧
              J 1 '' range (sourceReturnedArc K focus (b+τ δ) h κp)=
                range (sourceReturnedReference K focus (b+τ δ) h κp nz R rp.ne') := by
  obtain ⟨R,rp,η,ηpos,uniform⟩ := source_returned_pair_spatial_motion_uniform
    K focus nz left right caNeg.ne cbPos.ne' compact miss
  obtain ⟨B,Bp,rc,rcpos,family⟩ := source_frame_symmetric_cut_family K focus nz
    left right caNeg cbPos outerLateral outerTangent outerCurvature (lt_min ηpos ep)
  obtain ⟨rm,rmpos,motion⟩ := uniform B Bp.le
  refine ⟨R,rp,B,Bp,min rc rm,lt_min rcpos rmpos,?_⟩
  intro h hh
  have hc : h∈Ioo (0:ℝ) rc := ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
  have hm : h<rm := hh.2.trans_le (min_le_right ..)
  obtain ⟨k,τ,w,cont,all⟩ := family h hc
  refine ⟨k,τ,w,cont,?_⟩
  intro δ
  obtain ⟨small,ki,wi,hit,height⟩ := all δ
  have close : |(b+τ δ)-b|<η := by
    simpa only [add_sub_cancel_left] using! small.trans_le (min_le_left ..)
  have smalln : |(-h)|<rm := by simpa only [abs_neg,abs_of_pos hh.1] using! hm
  have smallp : |h|<rm := by simpa only [abs_of_pos hh.1] using! hm
  exact ⟨small.trans_le (min_le_right ..),ki,wi,hit,height,
    motion (b+τ δ) close (-h) h (neg_neg_of_pos hh.1) hh.1 smalln smallp height⟩

theorem original_source_cut_and_returned_pair_motion (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {a b ca cb ε : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (caNeg : ca<0) (cbPos : 0<cb)
    (outerLateral : sourceObservation K focus nz 1 (deriv K.curve b)≠0)
    (outerTangent : sourceObservation K focus nz 2 (deriv K.curve b)=0)
    (outerCurvature : sourceObservation K focus nz 2 (deriv (deriv K.curve) b)≠0)
    (ep : 0<ε) {S : Set Space} (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ (R : ℝ) (rp : 0<R), ∃ r > (0:ℝ), ∀ h∈Ioo (0:ℝ) r,
      ∃ d : ℝ, |d-b|<ε ∧ ∃ k : Time, ∃ w∈Ioo (0:ℝ) 1,
        (k:ℝ)∈Ioo (0:ℝ) 1 ∧
        edge (K.curve (focus-h)) (K.curve (focus+h)) k=
          edge (K.curve a) (K.curve d) w ∧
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
  obtain ⟨R,rp,B,_,r,rpos,family⟩ := source_cut_family_with_returned_pair_motion
    K focus nz left right caNeg cbPos outerLateral outerTangent outerCurvature ep compact miss
  refine ⟨R,rp,r,rpos,?_⟩
  intro h hh
  obtain ⟨k,τ,w,_,all⟩ := family h hh
  let zero : RegularizationStrength := ⟨0,le_rfl⟩
  obtain ⟨small,ki,wi,hit,_,motion⟩ := all zero
  refine ⟨b+τ zero,by simpa only [add_sub_cancel_left] using! small,k zero,w zero,wi,ki,?_,motion⟩
  simpa only [zero,regularizedOriginalPoint_zero,sub_eq_add_neg] using! hit

end
end Trefoil.MovingFocus
