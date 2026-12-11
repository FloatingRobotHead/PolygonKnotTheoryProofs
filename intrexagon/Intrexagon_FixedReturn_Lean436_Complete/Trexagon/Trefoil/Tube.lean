import TrexagonCompat
import Trefoil.Ambient

namespace Trefoil.Cap
open Set Metric
open scoped Topology NNReal

theorem fiber_shift_motion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : E →L[ℝ] ℝ) (D : C(ℝ,E)) (zero : ∀ s, p (D s)=0)
    (small : ∀ s, ‖D s‖ ≤ 1/2) (w : E → ℝ) (lip : LipschitzWith 1 w) :
    ∃ H : Time → E ≃ₜ E, Continuous (fun z : Time × E => H z.1 z.2) ∧
      Continuous (fun z : Time × E => (H z.1).symm z.2) ∧
      ∀ t x, H t x=x+(t.val*w x) • D (p x) := by
  let F (t : Time) (x : E) := x+(t.val*w x) • D (p x)
  let f (z : Time × E) (x : E) := z.2-(z.1.val*w x) • D (p z.2)
  have contr (z : Time × E) : ContractingWith (1/2) (f z) := by
    refine ⟨by apply NNReal.coe_lt_coe.mp; norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have L := lip.dist_le_mul y x
    rw [Real.dist_eq,dist_comm y x] at L
    have T := z.1.property.2
    change dist (z.2-_) (z.2-_) ≤ _
    rw [dist_eq_norm,sub_sub_sub_cancel_left,←sub_smul,←mul_sub,norm_smul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg z.1.property.1]
    calc
      _ ≤ 1 * dist x y * (1/2 : ℝ) := by
        apply mul_le_mul _ (small _) (norm_nonneg _) (by positivity)
        exact mul_le_mul T (by simpa using! L) (abs_nonneg _) zero_le_one
      _ = _ := by norm_num;ring
  let inv (z : Time × E) := (contr z).fixedPoint (f z)
  have ci : Continuous inv := continuous_fixed f contr (fun _ => by dsimp [f]; fun_prop)
  have cf : Continuous (fun z : Time × E => F z.1 z.2) := by
    have hw := lip.continuous
    dsimp [F]; fun_prop
  have same (t : Time) (x : E) : p (F t x)=p x := by simp [F,zero]
  let H (t : Time) : E ≃ₜ E := {
    toFun := F t, invFun := fun y => inv (t,y)
    left_inv := fun x => ((contr (t,F t x)).fixedPoint_unique (x := x) (by
      change F t x-(t.val*w x) • D (p (F t x))=x
      rw [same]; simp [F])).symm
    right_inv := fun y => by
      have eq := (contr (t,y)).fixedPoint_isFixedPt.eq
      change y-(t.val*w (inv (t,y))) • D (p y)=inv (t,y) at eq
      have h := congrArg p eq
      simp [zero] at h
      change inv (t,y)+(t.val*w (inv (t,y))) • D (p (inv (t,y)))=y
      rw [←h]; exact (eq_add_of_sub_eq eq).symm
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  exact ⟨H,cf,ci,fun _ _ => rfl⟩

theorem fiber_shift_fixing (p : Space →L[ℝ] ℝ) (D : C(ℝ,Space)) (zero : ∀ s, p (D s)=0)
    (small : ∀ s, ‖D s‖ ≤ 1/2) (w : Space → ℝ) (lip : LipschitzWith 1 w) (S : Set Space) :
    AmbientIsotopicFixing {x | w x=0} S ((fun x => x + w x • D (p x)) '' S) := by
  obtain ⟨H,cf,ci,action⟩ := fiber_shift_motion p D zero small w lip
  refine ⟨H,cf,ci,?_,?_,?_⟩
  · intro x; simp [action]
  · intro t x hx; simp [action,show w x=0 from hx]
  · apply Set.image_congr
    intro x _
    simp [action]

theorem fiber_shift (p : Space →L[ℝ] ℝ) (D : C(ℝ,Space)) (zero : ∀ s, p (D s)=0)
    (small : ∀ s, ‖D s‖ ≤ 1/2) (w : Space → ℝ) (lip : LipschitzWith 1 w) (S : Set Space) :
    AmbientIsotopic S ((fun x => x + w x • D (p x)) '' S) :=
  (fiber_shift_fixing p D zero small w lip S).forget

end Trefoil.Cap
