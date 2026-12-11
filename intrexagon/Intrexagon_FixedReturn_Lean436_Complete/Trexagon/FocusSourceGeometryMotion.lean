import TrexagonCompat
import FocusSourceGeometryBounds
import MovingFocusAnalyticPair

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

noncomputable section
set_option maxHeartbeats 400000

noncomputable def signedHeightHomeomorph (e : ℝ) (unit : e=1 ∨ e= -1) : HeightSpace ≃ₜ HeightSpace where
  toFun p := (e*p.1,p.2)
  invFun p := (e*p.1,p.2)
  left_inv p := by rcases unit with rfl|rfl <;> simp
  right_inv p := by rcases unit with rfl|rfl <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def sourceOrientedHeightChart (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0)
    (e : ℝ) (unit : e=1 ∨ e= -1) : HeightSpace ≃ₜ Space :=
  (signedHeightHomeomorph e unit).trans (sourceHeightChart K focus nz R rn)

theorem sourceOrientedHeightChart_symm (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0)
    (e : ℝ) (unit : e=1 ∨ e= -1) (x : Space) :
    (sourceOrientedHeightChart K focus nz R rn e unit).symm x =
      (e*(sourceAffineCoordinates K focus nz R rn x).1,
       (sourceAffineCoordinates K focus nz R rn x).2) := rfl

noncomputable def sourceReturnedReference (K : AnalyticKnot) (focus outer s κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) : Time → Space :=
  let C := sourceAffineCoordinates K focus nz R rn
  let A := sourceReturnedArc K focus outer s κ
  let p := sourceReturnedTransverse K focus outer s κ nz R rn
  fun u => sourceHeightChart K focus nz R rn
    ((C (A 0)).1+((C (A 1)).1-(C (A 0)).1)*(u:ℝ),canonicalReturn (p 0) (p 1) u)

@[simp] theorem sourceReturnedReference_zero (K : AnalyticKnot) (focus outer s κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    sourceReturnedReference K focus outer s κ nz R rn 0=sourceReturnedArc K focus outer s κ 0 := by
  let C := sourceAffineCoordinates K focus nz R rn
  let A := sourceReturnedArc K focus outer s κ
  let p := sourceReturnedTransverse K focus outer s κ nz R rn
  change sourceHeightChart K focus nz R rn
    ((C (A 0)).1+((C (A 1)).1-(C (A 0)).1)*0,canonicalReturn (p 0) (p 1) 0)=A 0
  rw [mul_zero,add_zero,canonicalReturn_zero]
  change C.symm (C (A 0))=A 0
  exact (sourceAffineCoordinates K focus nz R rn).symm_apply_apply _

@[simp] theorem sourceReturnedReference_one (K : AnalyticKnot) (focus outer s κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    sourceReturnedReference K focus outer s κ nz R rn 1=sourceReturnedArc K focus outer s κ 1 := by
  let C := sourceAffineCoordinates K focus nz R rn
  let A := sourceReturnedArc K focus outer s κ
  let p := sourceReturnedTransverse K focus outer s κ nz R rn
  change sourceHeightChart K focus nz R rn
    ((C (A 0)).1+((C (A 1)).1-(C (A 0)).1)*1,canonicalReturn (p 0) (p 1) 1)=A 1
  rw [mul_one,show (C (A 0)).1+((C (A 1)).1-(C (A 0)).1)=(C (A 1)).1 by ring,
    canonicalReturn_one]
  change C.symm (C (A 1))=A 1
  exact (sourceAffineCoordinates K focus nz R rn).symm_apply_apply _

noncomputable def sourceReturnedOrientedHeight (K : AnalyticKnot) (focus outer s κ : ℝ)
    (nz : torsionNumerator K focus≠0) (e : ℝ) : ℝ → ℝ :=
  returnedHeight (fun v => e*sourceCoordinate K focus nz 2 v) s
    (e*sourceObservation K focus nz 2 (K.curve outer-K.curve focus)) κ

private theorem returnedHeight_mul (z : ℝ → ℝ) (e s U κ x : ℝ) :
    returnedHeight (fun v => e*z v) s (e*U) κ x=e*returnedHeight z s U κ x := by
  unfold returnedHeight
  split_ifs <;> ring

theorem sourceReturnedOrientedHeight_source (K : AnalyticKnot) (focus outer κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0)
    {s : ℝ} (sn : s≠0) (e : ℝ) (u : Time) :
    sourceReturnedOrientedHeight K focus outer s κ nz e (2*(u:ℝ))/s =
      e*(sourceAffineCoordinates K focus nz R rn (sourceReturnedArc K focus outer s κ u)).1 := by
  rw [sourceReturnedOrientedHeight,returnedHeight_mul,mul_div_assoc]
  congr 1
  exact (sourceReturnedArc_height K focus outer κ (sourceObservation K focus nz 2) sn u).symm

theorem source_oriented_returned_in_chart (K : AnalyticKnot) (focus outer κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0)
    {s : ℝ} (sn : s≠0) (e : ℝ) (unit : e=1 ∨ e= -1) (u : Time) :
    sourceOrientedHeightChart K focus nz R rn e unit
      (commonHeightArc (sourceReturnedOrientedHeight K focus outer s κ nz e) s
        (sourceReturnedTransverse K focus outer s κ nz R rn) u)=
      sourceReturnedArc K focus outer s κ u := by
  apply (sourceOrientedHeightChart K focus nz R rn e unit).symm.injective
  rw [Homeomorph.symm_apply_apply,sourceOrientedHeightChart_symm]
  apply Prod.ext
  · exact sourceReturnedOrientedHeight_source K focus outer κ nz R rn sn e u
  · rfl

theorem source_oriented_reference_in_chart (K : AnalyticKnot) (focus outer κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0)
    {s : ℝ} (sn : s≠0) (e : ℝ) (unit : e=1 ∨ e= -1) (u : Time) :
    sourceOrientedHeightChart K focus nz R rn e unit
      (commonHeightReference (sourceReturnedOrientedHeight K focus outer s κ nz e) s
        (sourceReturnedTransverse K focus outer s κ nz R rn) u)=
      sourceReturnedReference K focus outer s κ nz R rn u := by
  let F := sourceReturnedOrientedHeight K focus outer s κ nz e
  let C := sourceAffineCoordinates K focus nz R rn
  let A := sourceReturnedArc K focus outer s κ
  have f0 : F 0=e*(C (A 0)).1*s := (div_eq_iff sn).mp (by
    simpa only [F,C,A,show 2*((0:Time):ℝ)=0 by norm_num] using!
      sourceReturnedOrientedHeight_source K focus outer κ nz R rn sn e (0:Time))
  have f2 : F 2=e*(C (A 1)).1*s := (div_eq_iff sn).mp (by
    simpa only [F,C,A,show 2*((1:Time):ℝ)=2 by norm_num] using!
      sourceReturnedOrientedHeight_source K focus outer κ nz R rn sn e (1:Time))
  change sourceHeightChart K focus nz R rn
    ((e*((F 0+(F 2-F 0)*(u:ℝ))/s)),
      canonicalReturn _ _ u)=sourceHeightChart K focus nz R rn
    ((C (A 0)).1+((C (A 1)).1-(C (A 0)).1)*(u:ℝ),canonicalReturn _ _ u)
  congr 1
  apply Prod.ext
  · rw [f0,f2]
    rcases unit with rfl|rfl <;> field_simp [sn] <;> ring
  · rfl

theorem actual_pencil_outer_quartic (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (outer d ψ : ℝ → ℝ)
    {M D A θ s : ℝ} (mnon : 0≤M) (dnon : 0≤D)
    (coords : sourceObservation K focus nz 2 (K.curve (outer θ)-K.curve focus)=d θ*ψ θ)
    (dbound : |d θ|≤M) (height : |ψ θ|≤D*θ^2) (slope : |θ|≤A*s^2) :
    |sourceObservation K focus nz 2 (K.curve (outer θ)-K.curve focus)|≤
      (M*D*A^2)*s^4 := by
  have sq : θ^2≤(A*s^2)^2 := by
    simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg θ) slope 2
  rw [coords,abs_mul]
  calc
    |d θ| * |ψ θ| ≤ M*(D*θ^2) := mul_le_mul dbound height (abs_nonneg _) mnon
    _ ≤ M*(D*(A*s^2)^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left sq dnon) mnon
    _ = (M*D*A^2)*s^4 := by ring

end
end Trefoil.MovingFocus
