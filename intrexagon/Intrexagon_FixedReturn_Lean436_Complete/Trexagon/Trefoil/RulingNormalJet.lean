import TrexagonCompat
import Trefoil.StationaryVertexSites

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
open private dependent_velocity from Trefoil.ClassifiedLoss
noncomputable section

theorem hasDerivAt_ruling_volume {f g h : ℝ → Space} {u v w : Space} {a : ℝ}
    (df : HasDerivAt f u a) (dg : HasDerivAt g v a) (dh : HasDerivAt h w a) :
    HasDerivAt (fun s => binormalForm (f s) (g s) (h s))
      (binormalForm u (g a) (h a) + binormalForm (f a) v (h a) + binormalForm (f a) (g a) w) a := by
  let P (j : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) j
  have F (j) := (P j).hasFDerivAt.comp_hasDerivAt a df
  have G (j) := (P j).hasFDerivAt.comp_hasDerivAt a dg
  have H (j) := (P j).hasFDerivAt.comp_hasDerivAt a dh
  let term (i j k : Fin 3) := ((((F i).mul (G j)).sub ((F j).mul (G i))).mul (H k))
  have proj_eq (j : Fin 3) (x : Space) : (EuclideanSpace.proj j) x = x j := rfl
  convert! ((term 1 2 0).add (term 2 0 1)).add (term 0 1 2) using 1
  dsimp [binormalForm,P]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, proj_eq]
  ring

noncomputable def rulingAxis (K : AnalyticKnot) (e : ℝ → ℝ) (s : ℝ) : Space := K.curve (e s)-K.curve s

theorem rulingAxis_analytic (K : AnalyticKnot) {e : ℝ → ℝ} {a : ℝ} (ae : AnalyticAt ℝ e a) :
    AnalyticAt ℝ (rulingAxis K e) a := ((K.analytic _ trivial).comp ae).sub (K.analytic _ trivial)

theorem rulingAxis_velocity (K : AnalyticKnot) {e : ℝ → ℝ} {a : ℝ} (ae : AnalyticAt ℝ e a) :
    deriv (rulingAxis K e) a=deriv e a • deriv K.curve (e a)-deriv K.curve a :=
  (((K.analytic _ trivial).differentiableAt.hasDerivAt.scomp a ae.differentiableAt.hasDerivAt).sub
    (K.analytic a trivial).differentiableAt.hasDerivAt).deriv

noncomputable def rulingBend (K : AnalyticKnot) (e : ℝ → ℝ) (s : ℝ) :=
  binormalForm (rulingAxis K e s) (deriv K.curve s) (deriv (deriv K.curve) s)

theorem rulingBend_analytic (K : AnalyticKnot) {e : ℝ → ℝ} {a : ℝ} (ae : AnalyticAt ℝ e a) :
    AnalyticAt ℝ (rulingBend K e) a := by
  let P (j : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) j
  have X (j) := ((P j).analyticAt _).comp (rulingAxis_analytic K ae)
  have V (j) := ((P j).analyticAt _).comp (K.analytic a trivial).deriv
  have W (j) := ((P j).analyticAt _).comp (K.analytic a trivial).deriv.deriv
  let term (i j k : Fin 3) := (((X i).mul (V j)).sub ((X j).mul (V i))).mul (W k)
  exact ((term 1 2 0).add (term 2 0 1)).add (term 0 1 2)

private theorem cycle (x y z : Space) : binormalForm x y z=binormalForm y z x := by
  simp [binormalForm]; ring

private theorem repeat_left (x y : Space) : binormalForm x y x=0 := by simp [binormalForm]; ring
private theorem repeat_right (x y : Space) : binormalForm x y y=0 := by simp [binormalForm]; ring

variable {K : AnalyticKnot} {a t : ℝ}

theorem FullLineTracking.axis_velocity_span (R : FullLineTracking K a t)
    (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (rank : rulingDet K R.endpoint a=0) :
    ∃ c m : ℝ, deriv (rulingAxis K R.endpoint) a =
      c • deriv K.curve a + m • (K.curve t-K.curve a) := by
  obtain ⟨k,m,v⟩ := R.developable_velocity ind rank
  have atEnd := v 1
  rw [lineVelocity,R.atAnchor] at atEnd
  simp only [sub_self,zero_smul,one_smul,zero_add,one_mul] at atEnd
  rw [rulingAxis_velocity K R.analytic,R.atAnchor,atEnd]
  exact ⟨k-1,m,by module⟩

theorem ContactRuling.bend_nonzero_of_persistent (D : ContactRuling K a t)
    (rank : rulingDet K D.tracking.endpoint a=0)
    (stable : rulingBend K D.tracking.endpoint a=0 →
      ∀ᶠ s in 𝓝 a, rulingBend K D.tracking.endpoint s=0) :
    rulingBend K D.tracking.endpoint a≠0 := by
  let X := rulingAxis K D.tracking.endpoint
  let V := deriv K.curve
  let W := deriv V
  let J := deriv W
  have tors : binormalForm (V a) (W a) (J a)≠0 := D.torsion a ⟨le_rfl,by linarith⟩ ⟨0,by simp⟩
  have axis : X a=K.curve t-K.curve a := by simp [X,rulingAxis,D.tracking.atAnchor]
  have anchor : LinearIndependent ℝ ![X a,V a] := axis ▸ D.anchor
  intro zero
  obtain ⟨c,m,slope⟩ := D.tracking.axis_velocity_span D.anchor rank
  change deriv X a = c • V a + m • (K.curve t-K.curve a) at slope
  rw [←axis] at slope
  have wz : binormalForm (V a) (X a) (W a)=0 := by
    change binormalForm (X a) (V a) (W a)=0 at zero
    simp [binormalForm] at zero ⊢; linear_combination -zero
  obtain ⟨h,k,decomp⟩ := dependent_velocity anchor wz
  have derivZero := hasDerivAt_ruling_volume
    (rulingAxis_analytic K D.tracking.analytic).differentiableAt.hasDerivAt
    (K.analytic a trivial).deriv.differentiableAt.hasDerivAt
    (K.analytic a trivial).deriv.deriv.differentiableAt.hasDerivAt
  have const : HasDerivAt (fun _ : ℝ => (0:ℝ))
      (binormalForm (deriv X a) (V a) (W a)+binormalForm (X a) (W a) (W a)+binormalForm (X a) (V a) (J a)) a :=
    derivZero.congr_of_eventuallyEq ((stable zero).mono fun _ eq => eq.symm)
  have eq := const.unique (hasDerivAt_const a (0:ℝ))
  have first : binormalForm (deriv X a) (V a) (W a)=0 := by
    rw [cycle,slope,map_add,map_smul,map_smul,repeat_left,←cycle (X a) (V a) (W a)]
    change binormalForm (X a) (V a) (W a)=0 at zero
    simp [zero]
  rw [first,repeat_right,zero_add,zero_add] at eq
  have flip : binormalForm (J a) (V a) (X a)= -binormalForm (X a) (V a) (J a) := by
    simp [binormalForm]; ring
  apply tors
  rw [cycle (V a) (W a) (J a),cycle (W a) (J a) (V a),decomp,map_add,map_smul,map_smul,
    repeat_right,flip,eq]
  simp

theorem FullLineTracking.axis_acceleration_normal (R : FullLineTracking K a t)
    (rank : rulingDet K R.endpoint a=0) {c m : ℝ}
    (vel : deriv (rulingAxis K R.endpoint) a =
      c • deriv K.curve a + m • (K.curve t-K.curve a)) :
    let X := rulingAxis K R.endpoint
    binormalForm (X a) (deriv K.curve a) (deriv (deriv X) a) =
      c * binormalForm (X a) (deriv K.curve a) (deriv (deriv K.curve) a) := by
  dsimp only
  let X := rulingAxis K R.endpoint
  let V := deriv K.curve
  have eqX : X a=K.curve t-K.curve a := by simp [X,rulingAxis,R.atAnchor]
  change deriv X a=c • V a + m • (K.curve t-K.curve a) at vel
  rw [←eqX] at vel
  have rankZero : ∀ᶠ s in 𝓝 a, binormalForm (X s) (V s) (deriv X s)=0 := by
    filter_upwards [R.constantRank rank,R.analytic.eventually_analyticAt] with s zero ae
    change binormalForm (X s) (V s) (deriv (rulingAxis K R.endpoint) s)=0
    rw [rulingAxis_velocity K ae,map_sub,repeat_right,sub_zero]
    change binormalForm (V s) (X s) _=0 at zero
    have flip (p q v : Space) : binormalForm p q v= -binormalForm q p v := by simp [binormalForm]; ring
    rw [flip,zero,neg_zero]
  have ax := rulingAxis_analytic K R.analytic
  have d := hasDerivAt_ruling_volume ax.differentiableAt.hasDerivAt
    (K.analytic a trivial).deriv.differentiableAt.hasDerivAt ax.deriv.differentiableAt.hasDerivAt
  have z := (d.congr_of_eventuallyEq (rankZero.mono fun _ eq => eq.symm)).unique (hasDerivAt_const a (0:ℝ))
  change binormalForm (deriv X a) (V a) (deriv X a)+
    binormalForm (X a) (deriv V a) (deriv X a)+binormalForm (X a) (V a) (deriv (deriv X) a)=0 at z
  rw [repeat_left,zero_add,vel,map_add,map_smul,map_smul,repeat_left,smul_zero,add_zero] at z
  change c * binormalForm (X a) (deriv V a) (V a)+_ = 0 at z
  have neg : binormalForm (X a) (deriv V a) (V a)= -binormalForm (X a) (V a) (deriv V a) := by
    simp [binormalForm]; ring
  rw [neg] at z
  change binormalForm (X a) (V a) _=_
  linarith

end
end Trefoil.OneHole.Extraction
