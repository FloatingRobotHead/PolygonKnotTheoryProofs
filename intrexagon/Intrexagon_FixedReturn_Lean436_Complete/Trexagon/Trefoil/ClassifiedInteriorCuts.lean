import TrexagonCompat
import Trefoil.ClassifiedEventSteps
import FocusSourceGoodCuts

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle MovingFocus Chunk9
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem classified_frame_coordinates {u : ℝ} (F : TangentJetFrame K u)
    (nz : torsionNumerator K u ≠ 0) (x : Space) (j : Fin 3) :
    sourceObservation K u nz j x = F.frame x j := by
  let B := sourceJetBasis K u nz
  have equiv : (sourceJetMap K u nz).toLinearMap = F.frame.toLinearMap := by
    apply B.ext
    intro k
    ext l
    change sourceObservation K u nz l (sourceJetBasis K u nz k) = F.frame (B k) l
    rw [sourceObservation_basis]
    have bv : (B : Fin 3 → Space) = _ := sourceJetBasis_vectors K u nz
    rw [show B k = _ from congrFun bv k]
    fin_cases k <;> fin_cases l <;> simp [F.tangent,F.acceleration,F.jerk,Matrix.cons_val_two]
  exact congrFun (LinearMap.congr_fun equiv x) j

noncomputable def TransverseSourceCut (K : AnalyticKnot) (a u h d : ℝ) : Prop :=
  a < u-h ∧ u-h < u ∧ u < u+h ∧ u+h < d ∧ d < a+1 ∧
  ∃ k ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
    edge (K.curve (u-h)) (K.curve (u+h)) k = edge (K.curve a) (K.curve d) w ∧
    LinearIndependent ℝ ![deriv K.curve d,K.curve (u+h)-K.curve (u-h),K.curve d-K.curve a] ∧
    (∃ᶠ z : Marks in 𝓝 ((a,u-h),(u+h,d)),
      ∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G)

theorem classified_interior_transverse_cuts (D : ContactRuling K a t)
    (G : RegressionHit D.tracking) (inside : G.u ∈ Ioo a t)
    (longitude : G.z ∈ Ioo (0:ℝ) 1) (short : t < a+1) :
    ∀ η > 0, ∃ r > 0, ∀ h ∈ Ioo (0:ℝ) r,
      ∃ d : ℝ, |d-t| < η ∧ TransverseSourceCut K a G.u h d := by
  have tangent : endpointTangent K a G.u := by
    refine ⟨-G.c a,?_⟩
    rw [G.anchor_on_tangent,neg_smul]
    abel
  have nz := D.torsion G.u G.inTurn tangent
  have atOne : K.curve t = edge (K.curve a) (K.curve t) 1 := by simp [edge]
  obtain ⟨P⟩ := D.tracking.hit atOne
  obtain ⟨c,_,coef,inc⟩ := G.tracked_tangent_family P
  have right := inc.self_of_nhds
  rw [P.source,G.branch.source] at right
  have different := longitude.2.ne'
  have nonfocal : ¬FocalCoordinate K D.tracking.endpoint a 1 :=
    fun q => different (D.tracking.unique_focus D.anchor 1 G.z q G.focal)
  obtain ⟨lat,normal,deriv2⟩ := G.tracked_lateral_jets P nonfocal different
  have factor : 1 - 1/G.z < 0 := sub_neg.mpr ((one_lt_div longitude.1).mpr (by simpa using! longitude.2))
  have cb : c a ≠ 0 := by rw [coef]; exact mul_ne_zero G.nonzero factor.ne
  obtain ⟨X,neg,pos⟩ : ∃ X : ℝ ≃L[ℝ] ℝ, X (G.c a) < 0 ∧ 0 < X (c a) := by
    rcases lt_or_gt_of_ne G.nonzero with neg | pos
    · refine ⟨ContinuousLinearEquiv.refl ℝ ℝ,neg,?_⟩
      change 0 < c a
      rw [coef]
      exact mul_pos_of_neg_of_neg neg factor
    · refine ⟨ContinuousLinearEquiv.neg ℝ,neg_lt_zero.mpr pos,?_⟩
      change 0 < -(c a)
      rw [coef]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg pos factor)
  have j1 : sourceObservation K G.u nz 1 (deriv K.curve t) ≠ 0 := by
    rwa [classified_frame_coordinates G.frame nz]
  have j2 : sourceObservation K G.u nz 2 (deriv K.curve t) = 0 := by
    rwa [classified_frame_coordinates G.frame nz]
  have j3 : sourceObservation K G.u nz 2 (deriv (deriv K.curve) t) ≠ 0 := by
    rw [classified_frame_coordinates G.frame nz,deriv2,←coef]
    exact div_ne_zero (pow_ne_zero 2 lat) cb
  intro η etaPos
  let day := (t - G.u)/3
  let turn := a+1-t
  let tol := min η (min day turn)
  have dayPos : 0 < day := by dsimp [day]; linarith only [inside.2]
  have turnPos : 0 < turn := sub_pos.mpr short
  have tolPos : 0 < tol := lt_min etaPos (lt_min dayPos turnPos)
  obtain ⟨_,_,r,rp,family⟩ := oriented_source_frame_transverse_cut_family K G.u nz
    G.anchor_on_tangent right X neg pos j1 j2 j3 tolPos
  refine ⟨min r (min (G.u-a) day),lt_min rp (lt_min (sub_pos.mpr inside.1) dayPos),?_⟩
  intro h hh
  have hr := hh.2.trans_le (min_le_left ..)
  have ha : h < G.u-a := hh.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hd : h < day := hh.2.trans_le ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨k,τ,w,_,all⟩ := family h ⟨hh.1,hr⟩
  let zero : RegularizationStrength := ⟨0,le_rfl⟩
  obtain ⟨small,ki,wi,hit,_,ind⟩ := all zero
  have eta := small.trans_le (min_le_left η (min day turn))
  have nearDay : |τ zero| < day := small.trans_le ((min_le_right ..).trans (min_le_left ..))
  have nearTurn : |τ zero| < turn := small.trans_le ((min_le_right ..).trans (min_le_right ..))
  have al : a < G.u-h := by linarith only [ha]
  have lr : G.u-h < G.u+h := by linarith only [hh.1]
  have rd : G.u+h < t+τ zero := by
    have low := (abs_lt.mp nearDay).1
    dsimp [day] at hd low
    linarith only [hd,low,inside.2]
  have span : t+τ zero < a+1 := by
    have high := (abs_lt.mp nearTurn).2
    dsimp [turn] at high
    linarith only [high]
  have crossing : edge (K.curve (G.u-h)) (K.curve (G.u+h)) (k zero) =
      edge (K.curve a) (K.curve (t+τ zero)) (w zero) := by
    simpa only [zero,regularizedOriginalPoint_zero,sub_eq_add_neg] using! hit
  have transverse : LinearIndependent ℝ ![deriv K.curve (t+τ zero),
      K.curve (G.u+h)-K.curve (G.u-h),K.curve (t+τ zero)-K.curve a] := by
    simpa only [zero,regularizedOriginalPoint_zero,sub_eq_add_neg] using! ind
  have planes := private_cuts_accumulate (nonplanar_of_source_cut_transversality transverse)
    al lr rd span ki wi crossing transverse
  exact ⟨t+τ zero,by simpa only [add_sub_cancel_left] using! eta,al,sub_lt_self _ hh.1,
    lt_add_of_pos_right _ hh.1,rd,span,k zero,ki,w zero,wi,crossing,transverse,planes⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
