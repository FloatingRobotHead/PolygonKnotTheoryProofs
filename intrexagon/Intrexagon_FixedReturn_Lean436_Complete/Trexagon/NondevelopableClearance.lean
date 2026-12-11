import TrexagonCompat
import NondevelopableRuling
import AlignedSpectatorClearance
import InscribedTrefoilWithHole

namespace Trefoil.Nondevelopable
open Set Metric OneHole
noncomputable section

noncomputable def TangentAt (K : AnalyticKnot) (X U W : Space) (s x l : ℝ) : Prop :=
  ∃ v : ℝ, deriv K.curve s=v • X+l • (U+x • W)

private theorem velocity_periodic (K : AnalyticKnot) : Function.Periodic (deriv K.curve) 1 := by
  intro t
  have d := ((K.analytic (t+1) trivial).differentiableAt.hasDerivAt.scomp t ((hasDerivAt_id t).add_const 1))
  change HasDerivAt (fun s => K.curve (s+1)) (1 • deriv K.curve (t+1)) t at d
  rw [funext K.periodic,one_smul] at d
  exact d.deriv.symm

theorem trefoil_of_overshoot (K : AnalyticKnot) {a e i j p q z : ℝ}
    (ae : a<e) (ei : e < i) (ij : i<j) (turn : j<a+1)
    (pp : 0<p) (pq : p<q) (qz : q<z)
    (X U W : Space) (ind : LinearIndependent ℝ ![X,U,W])
    (E : K.curve e=K.curve a+z • X) (P : K.curve i=K.curve a+p • X)
    (Q : K.curve j=K.curve a+q • X) {li lj la : ℝ} (same : 0<li*lj) (an : la≠0)
    (ti : TangentAt K X U W i p li) (tj : TangentAt K X U W j q lj)
    (ta : TangentAt K X U W a 0 la) : HasTrefoilHexagon K := by
  have zp := (pp.trans pq).trans qz
  let p' := (z-p)/z
  let q' := (z-q)/z
  have qp' : 0<q' := div_pos (sub_pos.mpr qz) zp
  have order : q'<p' := (div_lt_div_iff_of_pos_right zp).mpr (by linarith)
  have last : p'<1 := (div_lt_one zp).mpr (by linarith)
  have axis : K.curve (a+1)-K.curve e=(-z) • X := by rw [K.periodic a,E]; module
  have coef (x : ℝ) : ((z-x)/z)*z=z-x := div_mul_cancel₀ _ zp.ne'
  have hit {s x : ℝ} (h : K.curve s=K.curve a+x • X) :
      K.curve s = edge (K.curve e) (K.curve (a+1)) ((z-x)/z) := by
    rw [h,E,K.periodic a]; dsimp [edge]
    have cancel : (1-(z-x)/z)*z=x := by linarith only [coef x]
    simp only [smul_add,smul_smul,cancel]; module
  have newInd : LinearIndependent ℝ ![K.curve (a+1)-K.curve e,U+z • W,(-z) • W] := by
    rw [axis]; apply Fintype.linearIndependent_iff.mpr
    intro c ce n
    simp only [Fin.sum_univ_three] at ce
    have eq : (c 0*(-z)) • X+c 1 • U+((c 1-c 2)*z) • W=0 := by
      calc _ = c 0 • ((-z) • X)+c 1 • (U+z • W)+c 2 • ((-z) • W) := by module
           _ = 0 := ce
    have kill := Fintype.linearIndependent_iff.mp ind ![c 0*(-z),c 1,(c 1-c 2)*z]
      (by simpa only [Fin.sum_univ_three] using! eq)
    have a0 := (mul_eq_zero.mp (show c 0*(-z)=0 from kill 0)).resolve_right (neg_ne_zero.mpr zp.ne')
    have a1 : c 1=0 := kill 1
    have a2 := (mul_eq_zero.mp (show (c 1-c 2)*z=0 from kill 2)).resolve_right zp.ne'
    fin_cases n
    · exact a0
    · exact a1
    · change c 2=0
      linarith only [a1,a2]
  have transfer {s x l v : ℝ} (h : deriv K.curve s=v • X+l • (U+x • W)) :
      deriv K.curve s=(-v/z) • (K.curve (a+1)-K.curve e)+
        l • ((U+z • W)+((z-x)/z) • ((-z) • W)) := by
    rw [axis,h]; simp only [smul_smul,mul_neg,div_mul_cancel₀ _ zp.ne']
    module
  obtain ⟨vi,hi⟩ := ti; obtain ⟨vj,hj⟩ := tj; obtain ⟨va,ha⟩ := ta
  apply same_sign_inversion_gives_hexagon K ei ij turn (by linarith) qp' order last
    (hit P) (hit Q) (U+z • W) ((-z) • W) newInd same an (transfer hi) (transfer hj)
  rw [velocity_periodic K a]
  simpa [zp.ne'] using! transfer ha

theorem later_same_sign_misses_sweep (K : AnalyticKnot) {a i j p q : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (ai : a < i) (ij : i<j) (turn : j<a+1)
    (pp : 0<p) (pq : p<q)
    (X U W : Space) (ind : LinearIndependent ℝ ![X,U,W])
    (P : K.curve i=K.curve a+p • X) (Q : K.curve j=K.curve a+q • X)
    {li lj la : ℝ} (same : 0<li*lj) (an : la≠0)
    (ti : TangentAt K X U W i p li) (tj : TangentAt K X U W j q lj)
    (ta : TangentAt K X U W a 0 la) (free : ¬HasTrefoilHexagon K) :
    K.curve j ∉ AlignedCut.sweep (K.curve a) (closedArc K a i) := by
  have xn : X≠0 := ind.ne_zero 0
  have qp := pp.trans pq
  rintro ⟨r,hr,Y,hy,he⟩
  have vec : q • X = r • (Y-K.curve a) := by
    have eq := congrArg (fun v : Space => v-K.curve a) he
    rw [Q] at eq
    calc _ = (K.curve a+q • X)-K.curve a := by abel
         _ = ((1-r) • K.curve a+r • Y)-K.curve a := eq
         _ = _ := by module
  have rp : 0<r := hr.1.lt_of_ne (fun e => by
    rw [←e,zero_smul] at vec; exact smul_ne_zero qp.ne' xn vec)
  rcases hy with ⟨e,inside,rfl⟩|⟨s,hs,rfl⟩
  · let z := q/r
    have ez : K.curve e=K.curve a+z • X := by
      have eq := congrArg (fun v : Space => r⁻¹ • v) vec
      simp only [←mul_smul,inv_mul_cancel₀ rp.ne',one_smul] at eq
      rw [show z=r⁻¹*q by dsimp [z]; ring,eq]; abel
    have qle : q ≤ z := (le_div_iff₀ rp).mpr (by nlinarith [mul_nonneg qp.le (sub_nonneg.mpr hr.2)])
    have neq : q ≠ z := by
      intro qz
      have same : K.curve e=K.curve j := by rw [ez,←qz,Q]
      exact distinct_in_turn K ha inside.1 (inside.2.trans_lt ij) turn same.symm
    have ae : a<e := inside.1.lt_of_ne (by
      rintro rfl
      have eq : z • X=0 := by simpa using! (congrArg (fun y : Space => y-K.curve a) ez).symm
      exact smul_ne_zero (qp.trans_le qle).ne' xn eq)
    have ei : e < i := inside.2.lt_of_ne (by
      rintro rfl
      exact (pq.trans_le qle).ne (smul_left_injective ℝ xn (add_left_cancel (P.symm.trans ez))))
    exact free (trefoil_of_overshoot K ae ei ij turn pp pq (qle.lt_of_ne neq)
      X U W ind ez P Q same an ti tj ta)
  · have eq : q • X=(r*((1-s)*p)) • X := by
      rw [vec,P]; dsimp [edge]; module
    have heq := smul_left_injective ℝ xn eq
    have sl : (1-s)*p≤p := by nlinarith [mul_nonneg hs.1 pp.le]
    have lo : 0≤(1-s)*p := mul_nonneg (sub_nonneg.mpr hs.2) pp.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) lo]

end
end Trefoil.Nondevelopable
