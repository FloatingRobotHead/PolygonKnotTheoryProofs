import TrexagonCompat
import MovingFocus

namespace Trefoil.MovingFocus
open Set Metric
open scoped Topology

private noncomputable def weight (x : ℂ) : ℝ := max (1 - ‖x‖) 0

private noncomputable def coneMap {B : Type*} (p : B → ℂ) (v : B × ℂ) : B × ℂ :=
  (v.1,v.2 + weight v.2 • p v.1)

private theorem continuous_coneMap {B : Type*} [TopologicalSpace B]
    {p : B → ℂ} (hp : Continuous p) : Continuous (coneMap p) := by
  unfold coneMap weight
  fun_prop

private theorem cone_surjective {B : Type*} (p : B → ℂ) : Function.Surjective (coneMap p) := by
  rintro ⟨b,x⟩
  let f (a : ℝ) := weight (x-a • p b)-a
  have cf : Continuous f := by dsimp [f,weight]; fun_prop
  have h₀ : 0 ≤ f 0 := by simp [f,weight]
  have h₁ : f 1 ≤ 0 := by
    simp [f,weight,sub_nonpos,max_le_iff,norm_nonneg]
  obtain ⟨a,_,ea⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) cf.continuousOn
    (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨h₁,h₀⟩)
  have eq : weight (x-a • p b)=a := sub_eq_zero.mp ea
  exact ⟨(b,x-a • p b),Prod.ext rfl (by change x-a • p b + weight (x-a • p b) • p b = x; rw [eq]; abel)⟩

private theorem cone_quotient {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    {p : B → ℂ} (hp : Continuous p) : Topology.IsQuotientMap (coneMap p) := by
  apply IsClosedMap.isQuotientMap _ (continuous_coneMap hp) (cone_surjective p)
  intro S hS
  let disk := (univ : Set B) ×ˢ closedBall (0:ℂ) 1
  let out := {v : B × ℂ | 1 ≤ ‖v.2‖}
  have compactDisk : IsCompact disk := isCompact_univ.prod (isCompact_closedBall _ _)
  have closedOut : IsClosed out := isClosed_le continuous_const continuous_snd.norm
  have decomposition : coneMap p '' S = coneMap p '' (S ∩ disk) ∪ (S ∩ out) := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      rcases le_total ‖v.2‖ 1 with hi|ho
      · exact Or.inl ⟨v,⟨hv,⟨mem_univ _,by simpa [mem_closedBall] using! hi⟩⟩,rfl⟩
      · have E : coneMap p v = v := Prod.ext rfl (by simp [coneMap,weight,max_eq_right (sub_nonpos.mpr ho)])
        rw [E]
        exact Or.inr ⟨hv,ho⟩
    · rintro (⟨v,⟨hv,_⟩,rfl⟩|⟨hv,ho⟩)
      · exact ⟨v,hv,rfl⟩
      · change 1 ≤ ‖z.2‖ at ho
        exact ⟨z,hv,Prod.ext rfl (by simp [coneMap,weight,max_eq_right (sub_nonpos.mpr ho)])⟩
  rw [decomposition]
  exact ((compactDisk.inter_left hS).image (continuous_coneMap hp)).isClosed.union (hS.inter closedOut)

private theorem cone_fiber_inj {p : ℂ} (hp : ‖p‖ < 1) {x y : ℂ}
    (eq : x + weight x • p = y + weight y • p) : x = y := by
  have e : x-y=(weight y-weight x) • p := by rw [sub_smul]; rw [sub_eq_sub_iff_add_eq_add]; abel_nf at eq ⊢; exact eq
  have wl : LipschitzWith 1 weight := by
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro a b
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm,dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  have bound : |weight y-weight x| ≤ ‖x-y‖ := by
    simpa [Real.dist_eq,dist_eq_norm,norm_sub_rev x y] using! wl.dist_le_mul y x
  by_contra ne
  have positive : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have h : ‖x-y‖ = |weight y - weight x| * ‖p‖ := by
    conv_lhs => rw [e,norm_smul,Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right bound (norm_nonneg p),
    mul_lt_mul_of_pos_left hp positive]

private theorem cone_equiv {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (p q : C(B,ℂ)) (apart : ∀ b, p b = q b ∨ ‖p b‖ < 1 ∧ ‖q b‖ < 1) :
    ∃ H : B × ℂ ≃ₜ B × ℂ, (∀ v, H (coneMap p v) = coneMap q v) := by
  classical
  let recov (f : B → ℂ) (x : B × ℂ) := (cone_surjective f x).choose
  have recovers (f : B → ℂ) (x : B × ℂ) : coneMap f (recov f x) = x := (cone_surjective f x).choose_spec
  have move {f g : B → ℂ} (compat : ∀ b, f b = g b ∨ ‖f b‖ < 1) {u v : B × ℂ}
      (eq : coneMap f u = coneMap f v) : coneMap g u = coneMap g v := by
    rcases u with ⟨b,x⟩
    rcases v with ⟨c,y⟩
    have e : b=c := congrArg Prod.fst eq
    subst c
    rcases compat b with same|small
    · exact Prod.ext rfl (by simpa [coneMap, same] using! congrArg Prod.snd eq)
    · have e := cone_fiber_inj small (congrArg Prod.snd eq)
      change x = y at e
      rw [e]
  let F (u : B × ℂ) := coneMap q (recov p u)
  let G (u : B × ℂ) := coneMap p (recov q u)
  have Fcone (v) : F (coneMap p v) = coneMap q v :=
    move (fun b => (apart b).imp id And.left) (recovers _ _)
  have Gcone (v) : G (coneMap q v) = coneMap p v :=
    move (fun b => (apart b).imp Eq.symm And.right) (recovers _ _)
  have cf := (cone_quotient p.continuous).continuous_iff (g := F) |>.2
    (show Continuous (F ∘ coneMap p) by rw [show F ∘ coneMap p = coneMap q from funext Fcone]; exact continuous_coneMap q.continuous)
  have cg := (cone_quotient q.continuous).continuous_iff (g := G) |>.2
    (show Continuous (G ∘ coneMap q) by rw [show G ∘ coneMap q = coneMap p from funext Gcone]; exact continuous_coneMap p.continuous)
  exact ⟨{toFun := F, invFun := G, left_inv := fun x => by rw [show F x = _ from rfl,Gcone,recovers],
          right_inv := fun x => by rw [show G x = _ from rfl,Fcone,recovers],
          continuous_toFun := cf, continuous_invFun := cg},Fcone⟩

theorem straighten_closed_height_graph (p P : C(Time,ℂ))
    (interior : ∀ z, p z = P z ∨ ‖p z‖ < 1 ∧ ‖P z‖ < 1) :
    ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
      (∀ v, (H v).1 = v.1) ∧
      (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
      (∀ t z, H ((t,z),p z) =
        ((t,z),(1-(t:ℝ)) • p z + (t:ℝ) • P z)) ∧
      (∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x)) ∧
      (∀ z, p z = P z → ∀ t x, H ((t,z),x) = ((t,z),x)) := by
  let a : C(Time × Time,ℂ) := ⟨fun v => p v.2,p.continuous.comp continuous_snd⟩
  let b : C(Time × Time,ℂ) := ⟨fun v => (1-(v.1:ℝ)) • p v.2 + (v.1:ℝ) • P v.2,by fun_prop⟩
  have stationary (t z : Time) (eq : p z = P z) : a (t,z)=b (t,z) := by
    simp [a,b,eq]; ring
  have interior' (v : Time × Time) : a v = b v ∨ ‖a v‖ < 1 ∧ ‖b v‖ < 1 := by
    rcases interior v.2 with eq|h
    · exact Or.inl (stationary v.1 v.2 eq)
    have hmax : max ‖p v.2‖ ‖P v.2‖ < 1 := max_lt h.1 h.2
    refine Or.inr ⟨h.1,lt_of_le_of_lt ?_ hmax⟩
    calc ‖b v‖ ≤ _ := norm_add_le ..
         _ = (1-(v.1:ℝ))*‖p v.2‖ + (v.1:ℝ)*‖P v.2‖ := by
              rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr v.1.2.2),abs_of_nonneg v.1.2.1]
         _ ≤ (1-(v.1:ℝ))*max ‖p v.2‖ ‖P v.2‖ + (v.1:ℝ)*max ‖p v.2‖ ‖P v.2‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr v.1.2.2))
                (mul_le_mul_of_nonneg_left (le_max_right ..) v.1.2.1)
         _ = _ := by ring
  obtain ⟨H,hh⟩ := cone_equiv a b interior'
  have fixedFiber (v : Time × Time) (hv : a v = b v) (x : ℂ) : H (v,x) = (v,x) := by
    obtain ⟨⟨w,y⟩,pre⟩ := cone_surjective a (v,x)
    have wv : w = v := congrArg Prod.fst pre
    subst w
    rw [←pre,hh]
    simp [coneMap,hv]
  refine ⟨H,?_,fun z => fixedFiber (0,z) (by simp [a,b]),?_,?_,fun z eq t => fixedFiber (t,z) (stationary t z eq)⟩
  · intro v; obtain ⟨w,rfl⟩ := cone_surjective a v; rw [hh]; rfl
  · intro t z
    simpa [coneMap,weight,a,b] using! hh ((t,z),0)
  · intro v x hx
    simpa [coneMap,weight,max_eq_right (sub_nonpos.mpr hx)] using! hh (v,x)

end Trefoil.MovingFocus
