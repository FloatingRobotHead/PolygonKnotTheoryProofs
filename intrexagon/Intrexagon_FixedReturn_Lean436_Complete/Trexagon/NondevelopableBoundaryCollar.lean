import TrexagonCompat
import Trefoil.Ambient

namespace Trefoil.Nondevelopable
open Set Metric
open scoped Topology NNReal
noncomputable section

theorem moving_boundary_mark_collar
    (χ : C(ℝ,ℝ)) (cutoff : ∀ z, χ z ∈ Icc (0:ℝ) 1)
    {r : ℝ} (rp : 0<r) (Q : ℂ) (small : ‖Q‖≤r/2) :
    ∃ H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ),
      Continuous (fun z : Time × (ℝ × ℂ) => H z.1 z.2) ∧
      Continuous (fun z : Time × (ℝ × ℂ) => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t z x, H t (z,x) =
        (z,x+((t:ℝ)*χ z*(max (r-‖x‖) 0/r)) • Q)) ∧
      (∀ t z x, χ z=0 ∨ r≤‖x‖ → H t (z,x)=(z,x)) ∧
      (∀ t z, H t (z,0)=(z,((t:ℝ)*χ z) • Q)) ∧
      (∀ t x, dist (H t x) x ≤ ‖Q‖) := by
  let d : ℂ := r⁻¹ • Q
  have dn : ‖d‖≤1/2 := by
    simp only [d,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
      inv_mul_eq_div,div_le_iff₀ rp]
    linarith
  let w (x : ℂ) : ℝ := max (r-‖x‖) 0
  have wl : LipschitzWith 1 w := by
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    simpa only [dist_eq_norm] using! abs_norm_sub_norm_le x y
  let D (x : ℂ) := w x • d
  have dl : LipschitzWith (1/2) D := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (w x • d) (w y • d) ≤ _
    rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,←Real.dist_eq]
    have h := wl.dist_le_mul x y
    simp only [NNReal.coe_one,one_mul] at h
    calc
      dist (w x) (w y)*‖d‖ ≤ dist x y*(1/2) :=
        mul_le_mul h dn (norm_nonneg _) dist_nonneg
      _ = _ := by norm_num; ring
  let amp (t : Time) (z : ℝ) := (t:ℝ)*χ z
  have amp_bounds (t : Time) (z : ℝ) : amp t z∈Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg t.property.1 (cutoff z).1,?_⟩
    exact (mul_le_mul_of_nonneg_left (cutoff z).2 t.property.1).trans
      (by simpa using! t.property.2)
  let f (z : Time × (ℝ × ℂ)) (x : ℂ) := z.2.2-amp z.1 z.2.1 • D x
  have contr (z) : ContractingWith (1/2) (f z) := by
    refine ⟨by apply NNReal.coe_lt_coe.mp; norm_num,
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (z.2.2-_) (z.2.2-_) ≤ _
    rw [dist_eq_norm,sub_sub_sub_cancel_left,←smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (amp_bounds z.1 z.2.1).1,←dist_eq_norm]
    calc
      amp z.1 z.2.1 * dist (D y) (D x) ≤ dist (D y) (D x) :=
        mul_le_of_le_one_left dist_nonneg (amp_bounds z.1 z.2.1).2
      _ ≤ _ := by simpa only [dist_comm y x] using! dl.dist_le_mul y x
  let inv (z : Time × (ℝ × ℂ)) := (contr z).fixedPoint (f z)
  have ci : Continuous inv := continuous_fixed f contr
    (fun _ => by dsimp [f,amp]; fun_prop)
  let F (t : Time) (x : ℝ × ℂ) : ℝ × ℂ := (x.1,x.2+amp t x.1 • D x.2)
  let H (t : Time) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := {
    toFun := F t
    invFun := fun x => (x.1,inv (t,x))
    left_inv := fun x => Prod.ext rfl
      ((contr (t,F t x)).fixedPoint_unique (x:=x.2)
        (by change (x.2+_)-_=x.2; abel)).symm
    right_inv := fun x => Prod.ext rfl
      (eq_add_of_sub_eq ((contr (t,x)).fixedPoint_isFixedPt.eq)).symm
    continuous_toFun := by dsimp [F,amp,D,w]; fun_prop
    continuous_invFun := continuous_fst.prodMk
      (ci.comp (continuous_const.prodMk continuous_id)) }
  have eval (t : Time) (z : ℝ) (x : ℂ) : H t (z,x)=
      (z,x+((t:ℝ)*χ z*(max (r-‖x‖) 0/r)) • Q) := by
    change (z,x+amp t z • D x)=_
    simp only [amp,D,w,d,smul_smul]
    congr 3
  refine ⟨H,?_,?_,?_,eval,?_,?_,?_⟩
  · dsimp [H,F,amp,D,w]; fun_prop
  · exact continuous_snd.fst.prodMk ci
  · rintro ⟨z,x⟩; simp [eval]
  · intro t z x hx
    rw [eval]
    rcases hx with zero|outside
    · simp [zero]
    · simp [max_eq_right (sub_nonpos.mpr outside)]
  · intro t z
    rw [eval]
    simp [rp.le,rp.ne']
  · rintro t ⟨z,x⟩
    rw [eval]
    have weight_nonneg : 0 ≤ max (r-‖x‖) 0/r := div_nonneg (le_max_right ..) rp.le
    have weight_le : max (r-‖x‖) 0/r ≤ 1 := by
      rw [div_le_one rp]
      exact max_le (by linarith [norm_nonneg x]) rp.le
    have coeff_nonneg : 0 ≤ (t:ℝ)*χ z*(max (r-‖x‖) 0/r) :=
      mul_nonneg (amp_bounds t z).1 weight_nonneg
    have coeff_le : (t:ℝ)*χ z*(max (r-‖x‖) 0/r) ≤ 1 :=
      (mul_le_mul_of_nonneg_left weight_le (amp_bounds t z).1).trans
        (by simpa using! (amp_bounds t z).2)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,
      add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg coeff_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg Q) coeff_le

theorem two_face_collar_motion
    (χ₀ χ₁ : C(ℝ,ℝ)) (cutoff₀ : ∀ z, χ₀ z∈Icc (0:ℝ) 1)
    (cutoff₁ : ∀ z, χ₁ z∈Icc (0:ℝ) 1)
    {z₀ z₁ r₀ r₁ : ℝ} (rp₀ : 0<r₀) (rp₁ : 0<r₁)
    (at₀ : χ₀ z₀=1 ∧ χ₁ z₀=0) (at₁ : χ₀ z₁=0 ∧ χ₁ z₁=1)
    (P₀ P₁ Q₀ Q₁ : ℂ) (fixed₀ : r₀≤‖P₀‖) (fixed₁ : r₁≤‖P₁‖)
    (small₀ : ‖Q₀‖≤r₀/2) (small₁ : ‖Q₁‖≤r₁/2) :
    ∃ H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ),
      Continuous (fun z : Time × (ℝ × ℂ) => H z.1 z.2) ∧
      Continuous (fun z : Time × (ℝ × ℂ) => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t, H t (z₀,P₀)=(z₀,P₀) ∧ H t (z₁,P₁)=(z₁,P₁)) ∧
      (H 1 (z₀,0)=(z₀,Q₀) ∧ H 1 (z₁,0)=(z₁,Q₁)) ∧
      (∀ t z x, (χ₀ z=0 ∨ r₀≤‖x‖) → (χ₁ z=0 ∨ r₁≤‖x‖) →
        H t (z,x)=(z,x)) ∧
      (∀ t x, dist (H t x) x ≤ ‖Q₀‖+‖Q₁‖) := by
  obtain ⟨L,lc,li,lstart,_,lf,lmark,lbound⟩ :=
    moving_boundary_mark_collar χ₀ cutoff₀ rp₀ Q₀ small₀
  obtain ⟨R,rc,ri,rstart,_,rf,rmark,rbound⟩ :=
    moving_boundary_mark_collar χ₁ cutoff₁ rp₁ Q₁ small₁
  let H (t : Time) := (L t).trans (R t)
  have val (t : Time) (x : ℝ × ℂ) : H t x=R t (L t x) := rfl
  refine ⟨H,?_,?_,?_,?_,?_,?_,?_⟩
  · exact rc.comp (continuous_fst.prodMk lc)
  · exact li.comp (continuous_fst.prodMk ri)
  · intro x
    rw [val,lstart,rstart]
  · intro t
    constructor
    · rw [val,lf t z₀ P₀ (Or.inr fixed₀),rf t z₀ P₀ (Or.inl at₀.2)]
    · rw [val,lf t z₁ P₁ (Or.inl at₁.1),rf t z₁ P₁ (Or.inr fixed₁)]
  · constructor
    · rw [val,lmark,at₀.1]
      simpa using! rf 1 z₀ Q₀ (Or.inl at₀.2)
    · rw [val,lf 1 z₁ 0 (Or.inl at₁.1),rmark,at₁.2]
      norm_num
  · intro t z x a b
    rw [val,lf t z x a,rf t z x b]
  · intro t x
    exact (dist_triangle (H t x) (L t x) x).trans (by
      change dist (R t (L t x)) (L t x)+dist (L t x) x≤_
      linarith [rbound t (L t x),lbound t x])

end
end Trefoil.Nondevelopable
