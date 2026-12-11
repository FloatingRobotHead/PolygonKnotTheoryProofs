import TrexagonCompat
import GraphDisplacementExtension

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal RealInnerProductSpace
noncomputable section

theorem chord_coordinate {A B : Space} (ab : A≠B) :
    ∃p : Space →L[ℝ] ℝ,p (B-A)=1 := by
  have ne : B-A≠0 := sub_ne_zero.mpr ab.symm
  let p : Space →L[ℝ] ℝ := (‖B-A‖^2)⁻¹ • innerSL ℝ (B-A)
  refine ⟨p,?_⟩
  change (‖B-A‖^2)⁻¹*⟪B-A,B-A⟫=1
  rw [real_inner_self_eq_norm_sq,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))]

noncomputable def affineReturnDisplacement (p : Space →L[ℝ] ℝ) (A B : Space)
    (target : Space×Space) (x : Space) : Space :=
  (target.1-A)+p (x-A) • ((target.2-B)-(target.1-A))

theorem affineReturnDisplacement_on_chord
    (p : Space →L[ℝ] ℝ) (A B : Space) (pB : p (B-A)=1)
    (target : Space×Space) (u : ℝ) :
    affineReturnDisplacement p A B target (edge A B u)=
      edge target.1 target.2 u-edge A B u := by
  have cp : p (edge A B u-A)=u := by
    rw [show edge A B u-A=u • (B-A) by unfold edge;module,map_smul,pB]
    simp
  rw [affineReturnDisplacement,cp]
  unfold edge
  module

theorem affineReturnDisplacement_lipschitz
    (p : Space →L[ℝ] ℝ) (A B : Space) (target : Space×Space) :
    LipschitzWith (‖p‖₊*‖(target.2-B)-(target.1-A)‖₊)
      (affineReturnDisplacement p A B target) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have diff : affineReturnDisplacement p A B target x-
      affineReturnDisplacement p A B target y=
      p (x-y) • ((target.2-B)-(target.1-A)) := by
    simp only [affineReturnDisplacement,map_sub]
    module
  rw [dist_eq_norm,diff,norm_smul]
  have bound := mul_le_mul_of_nonneg_right (p.le_opNorm (x-y))
    (norm_nonneg ((target.2-B)-(target.1-A)))
  simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_comm,mul_left_comm,mul_assoc] using! bound

theorem affineReturnDisplacement_small
    (p : Space →L[ℝ] ℝ) (A B : Space) {Q : Set Space} (compact : IsCompact Q)
    (ε : ℝ≥0) (positive : 0<ε) :
    ∀ᶠtarget : Space×Space in 𝓝 (A,B),
      LipschitzWith ε (affineReturnDisplacement p A B target) ∧
      ∀x∈Q,‖affineReturnDisplacement p A B target x‖<(ε:ℝ) := by
  let cost (target : Space×Space) : ℝ≥0 :=
    ‖p‖₊*‖(target.2-B)-(target.1-A)‖₊
  have cc : Continuous cost := by dsimp [cost];fun_prop
  have small : ∀ᶠtarget in 𝓝 (A,B),cost target<ε :=
    cc.continuousAt.eventually_lt_const (by simpa [cost] using! positive)
  have continuousData :
      Continuous (fun z : (Space×Space)×Space =>
        affineReturnDisplacement p A B z.1 z.2) := by
    dsimp [affineReturnDisplacement]
    fun_prop
  have values : ∀ᶠtarget in 𝓝 (A,B),
      ∀x∈Q,‖affineReturnDisplacement p A B target x‖<(ε:ℝ) := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    apply continuousData.norm.continuousAt.eventually_lt_const
    simpa [affineReturnDisplacement] using! (show (0:ℝ)<ε from positive)
  filter_upwards [small,values] with target close fit
  exact ⟨(affineReturnDisplacement_lipschitz p A B target).weaken close.le,fit⟩

noncomputable def chordDisplacement (A B : Space) (target : Space×Space) (u : ℝ) : Space :=
  edge target.1 target.2 u-edge A B u

theorem chordDisplacement_lipschitz (A B : Space) (target : Space×Space) :
    LipschitzWith ‖(target.2-B)-(target.1-A)‖₊ (chordDisplacement A B target) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have diff : chordDisplacement A B target s-chordDisplacement A B target t=
      (s-t) • ((target.2-B)-(target.1-A)) := by
    dsimp [chordDisplacement,edge]
    module
  rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,coe_nnnorm,Real.dist_eq,mul_comm]

theorem chordDisplacement_small (A B : Space) (ε : ℝ≥0) (positive : 0<ε) :
    ∀ᶠtarget : Space×Space in 𝓝 (A,B),
      LipschitzOnWith ε (chordDisplacement A B target) (Icc (0:ℝ) 1) ∧
      ∀u∈Icc (0:ℝ) 1,‖chordDisplacement A B target u‖<(ε:ℝ) := by
  have cost : Continuous (fun target : Space×Space => ‖(target.2-B)-(target.1-A)‖₊) := by fun_prop
  have small : ∀ᶠtarget : Space×Space in 𝓝 (A,B),‖(target.2-B)-(target.1-A)‖₊<ε :=
    cost.continuousAt.eventually_lt_const (by simpa using! positive)
  have cont : Continuous (fun z : (Space×Space)×ℝ => chordDisplacement A B z.1 z.2) := by
    dsimp [chordDisplacement,edge]
    fun_prop
  have values : ∀ᶠtarget : Space×Space in 𝓝 (A,B),
      ∀u∈Icc (0:ℝ) 1,‖chordDisplacement A B target u‖<(ε:ℝ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    apply cont.norm.continuousAt.eventually_lt_const
    simpa [chordDisplacement] using! (show (0:ℝ)<ε from positive)
  filter_upwards [small,values] with target close fit
  exact ⟨((chordDisplacement_lipschitz A B target).weaken close.le).lipschitzOnWith,fit⟩

theorem affineReturnDisplacement_linear_germ
    (p : Space →L[ℝ] ℝ) (A B : Space) (pB : p (B-A)=1)
    (target : Space×Space)
    (small : ‖p‖₊*‖(target.2-B)-(target.1-A)‖₊<1) :
    ∃J : Space ≃L[ℝ] Space,
      (∀x y : Space,x+affineReturnDisplacement p A B target x=
        y+affineReturnDisplacement p A B target y+J (x-y)) ∧
      J (B-A)=target.2-target.1 := by
  let V := (target.2-B)-(target.1-A)
  let L : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space+p.smulRight V
  have lip : LipschitzWith (‖p‖₊*‖V‖₊) (fun x : Space => p x • V) := by
    have h := affineReturnDisplacement_lipschitz p 0 0 (0,V)
    have eq : affineReturnDisplacement p 0 0 (0,V)=(fun x : Space => p x • V) := by
      funext x
      simp [affineReturnDisplacement]
    simpa only [eq,Prod.fst,Prod.snd,sub_zero,sub_self] using! h
  obtain ⟨H,_,_,form⟩ := small_displacement_motion small lip
  have eq : (L : Space → Space)=H 1 := by
    funext x
    simpa [L] using! (form 1 x).symm
  have bij : Function.Bijective (L : Space → Space) := by rw [eq];exact (H 1).bijective
  let J := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have action (x : Space) : J x=x+p x • V := rfl
  refine ⟨J,?_,?_⟩
  · intro x y
    rw [action]
    dsimp [affineReturnDisplacement,V]
    rw [map_sub,map_sub,map_sub]
    module
  · rw [action,pB,one_smul]
    dsimp [V]
    abel

end
end Trefoil.GraphMotion
