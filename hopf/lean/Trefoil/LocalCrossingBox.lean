import TrexagonCompat
import Trefoil.PhysicalCrossingChart

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology

noncomputable def cylinder : Set (ℝ × ℂ) := Icc 0 1 ×ˢ closedBall 0 1

private noncomputable def inset (h k : ℝ) (hp : 0 < h) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := by
  let F (p : ℝ × ℂ) : ℝ × ℂ := (1/2+h*(p.1-1/2),
    ⟨h*p.2.re,h*p.2.im+2*k*(1-h^2)*(1-2*p.1)*p.2.re⟩)
  let G (p : ℝ × ℂ) : ℝ × ℂ := (1/2+(p.1-1/2)/h,
    ⟨p.2.re/h,(p.2.im-2*k*(1-h^2)*((1-2*p.1)/h)*(p.2.re/h))/h⟩)
  refine {
    toFun := F
    invFun := G
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro p
    apply Prod.ext
    · dsimp [F,G]; field_simp [hp.ne'] <;> ring
    · apply Complex.ext <;> dsimp [F,G] <;> field_simp [hp.ne'] <;> ring
  · intro p
    apply Prod.ext
    · dsimp [F,G]; field_simp [hp.ne'] <;> ring
    · apply Complex.ext <;> dsimp [F,G] <;> field_simp [hp.ne'] <;> ring
  · apply Continuous.prodMk
    · try dsimp only [F]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : ℝ × ℂ =>
        (h*p.2.re,h*p.2.im+2*k*(1-h^2)*(1-2*p.1)*p.2.re))
      fun_prop
  · apply Continuous.prodMk
    · try dsimp only [G]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : ℝ × ℂ =>
        (p.2.re/h,(p.2.im-2*k*(1-h^2)*((1-2*p.1)/h)*(p.2.re/h))/h))
      fun_prop

private theorem central_inset_affine (h : ℝ) (hp : 0<h) (p q : ℝ × ℂ) (v : ℝ) :
    inset h 0 hp ((1-v) • p + v • q) = (1-v) • inset h 0 hp p + v • inset h 0 hp q := by
  apply Prod.ext
  · dsimp [inset]; ring
  · apply Complex.ext <;> simp [inset] <;> ring

private theorem inset_on_slice (h k : ℝ) (hp : 0<h) (z : ℝ) (p q : ℂ) (v : ℝ) :
    (inset h k hp (z,(1-v) • p+v • q)).2 =
      (1-v) • (inset h k hp (z,p)).2 + v • (inset h k hp (z,q)).2 := by
  apply Complex.ext <;> simp [inset] <;> ring

private theorem inset_family (h : ℝ) (hp : 0 < h) (k : C(ℝ,ℝ)) :
    Continuous (fun v : ℝ × (ℝ × ℂ) => inset h (k v.1) hp v.2) ∧
    Continuous (fun v : ℝ × (ℝ × ℂ) => (inset h (k v.1) hp).symm v.2) := by
  constructor
  · apply Continuous.prodMk
    · try dsimp only [inset]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : ℝ × (ℝ × ℂ) =>
        (h*v.2.2.re,h*v.2.2.im+2*k v.1*(1-h^2)*(1-2*v.2.1)*v.2.2.re))
      fun_prop
  · apply Continuous.prodMk
    · try dsimp only [inset]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : ℝ × (ℝ × ℂ) =>
        (v.2.2.re/h,(v.2.2.im-2*k v.1*(1-h^2)*((1-2*v.2.1)/h)*(v.2.2.re/h))/h))
      fun_prop

private theorem affine_chord_injective (H : Space ≃ₜ ℝ × ℂ) (p q : Space)
    (linear : ∀ v, (H (edge p q v)).1 = (1-v)*(H p).1+v*(H q).1)
    (sections : ∀ z : Time, ∃ i : ℝ, (H (edge p q i)).1 = z.val) :
    Function.Injective (fun i => (H (edge p q i)).1) := by
  obtain ⟨i,hi⟩ := sections 0
  obtain ⟨j,hj⟩ := sections 1
  have ne : (H q).1-(H p).1 ≠ 0 := by
    intro h
    rw [linear,sub_eq_zero.mp h] at hi hj
    change _ = (0:ℝ) at hi
    change _ = (1:ℝ) at hj
    linarith only [hi,hj]
  intro v w eq
  change (H (edge p q v)).1 = (H (edge p q w)).1 at eq
  rw [linear,linear] at eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (v-w)*((H q).1-(H p).1) = 0 by linear_combination eq)).resolve_right ne

theorem marked_local_chord_box_with_fixed_normal (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      (∃ n : Space, ∀ (s z y : ℝ), box s (z,⟨0,y⟩)=box s (z,0)+y • n) ∧
      (∀ (s z : ℝ) (p q : ℂ) (v : ℝ), box s (z,(1-v) • p+v • q) =
        edge (box s (z,p)) (box s (z,q)) v) ∧
      (∀ p q v, box b ((1-v) • p + v • q) = edge (box b p) (box b q) v) ∧
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      ∃ ρ>0, ∃ shift g : C(ℝ,ℝ), shift b=0 ∧ g b=1 ∧
        ∀ᶠ s in 𝓝 b, ∀ z : Time,
          let i := v₀+shift s+ρ*(1-2*(z:ℝ))
          let v := (w+ρ*(1-2*(z:ℝ)))/g s
          i∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧
          box s (z.val,0)=edge (K.curve l) (K.curve r) i ∧
          box s (z.val,crossingStrand (height s) z)=edge (K.curve a) (K.curve s) v := by
  obtain ⟨chart,e,shift,g,k,he,sb,gb,kb,forward,back,⟨n,normal⟩,sliceAff,central,aff,segments,models⟩ :=
    actual_chord_tangles_with_fixed_normal K hv₀ hw hit independent
  let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
  have atMid := (segments.self_of_nhds mid).2.2.1
  have co : chart b (edge (K.curve l) (K.curve r) v₀) = ((1/2:ℝ),(0:ℂ)) := by
    simpa [mid,sb] using! atMid
  have center : (chart b).symm ((1/2:ℝ),(0:ℂ)) ∈ W := by rwa [←co,(chart b).symm_apply_apply]
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhds_iff.mp (((chart b).symm.continuous.continuousAt).eventually (openW.mem_nhds center))
  let h := min δ 1 / 2
  have hp : 0 < h := half_pos (lt_min hδ zero_lt_one)
  have hδ' : h < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left ..)
  have h1 : h < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right ..)
  let box (s : ℝ) := (inset h (k s) hp).trans (chart s).symm
  let height : C(ℝ,ℝ) := ⟨fun s => k s/h,k.continuous.div_const h⟩
  have hzero : height b = 0 := by simp [height,kb]
  have fam := inset_family h hp k
  have cf : Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) :=
    back.comp (continuous_fst.prodMk fam.1)
  have ci : Continuous (fun v : ℝ × Space => (box v.1).symm v.2) :=
    fam.2.comp (continuous_fst.prodMk forward)
  have localBox : ∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).eventually_forall_of_forall_eventually
    intro y hy
    apply cf.continuousAt.eventually (openW.mem_nhds ?_)
    apply near
    have yn : ‖y.2‖ ≤ 1 := by simpa using! hy.2
    have coord : inset h (k b) hp y = (1/2+h*(y.1-1/2),h • y.2) := by
      refine Prod.ext ?_ ?_
      · rfl
      apply Complex.ext <;> simp [inset,kb,Complex.real_smul]
    change dist (inset h (k b) hp y) ((1/2:ℝ),(0:ℂ)) < δ
    rw [coord,Prod.dist_eq,max_lt_iff]
    constructor
    · change |1/2+h*(y.1-1/2)-1/2| < δ
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hp]
      apply lt_of_le_of_lt (mul_le_of_le_one_right hp.le ?_) hδ'
      exact abs_le.mpr ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
    · rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_le_of_le_one_right hp.le yn).trans_lt hδ'
  let slice (z : Time) : Time := ⟨1/2+h*(z.val-1/2), by
    constructor <;> nlinarith [mul_nonneg hp.le z.property.1,
      mul_nonneg hp.le (sub_nonneg.mpr z.property.2)]⟩
  have sec (s) (z : Time) : inset h (k s) hp (z.val,0) = ((slice z).val,0) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Complex.ext <;> simp [inset]
  have ret (s) (z : Time) : inset h (k s) hp (z.val,crossingStrand (height s) z) =
      ((slice z).val,crossingStrand (k s) (slice z)) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Complex.ext <;> dsimp [inset,crossingStrand,slice,height] <;> field_simp [hp.ne'] <;> ring
  have centralBox (p q : ℝ × ℂ) (v : ℝ) : box b ((1-v) • p + v • q) = edge (box b p) (box b q) v := by
    apply (chart b).injective
    rw [central]
    simp only [box,Homeomorph.trans_apply,Homeomorph.apply_symm_apply,kb]
    exact central_inset_affine ..
  refine ⟨box,height,?_,?_,centralBox,hzero,cf,ci,?_,?_,e*h,mul_pos he hp,shift,g,sb,gb,?_⟩
  · refine ⟨h • n,?_⟩
    intro s z y
    have convert! (v : ℝ) : inset h (k s) hp (z,⟨0,v⟩)=(1/2+h*(z-1/2),⟨0,h*v⟩) := by
      refine Prod.ext ?_ ?_
      · rfl
      apply Complex.ext <;> simp [inset]
    change (chart s).symm (inset h (k s) hp (z,⟨0,y⟩)) =
      (chart s).symm (inset h (k s) hp (z,⟨0,0⟩)) + y • h • n
    rw [convert!,convert!,mul_zero,normal,smul_smul,mul_comm y h]
    rfl
  · intro s z p q v
    let f (w : ℂ) := (inset h (k s) hp (z,w)).2
    change (chart s).symm (1/2+h*(z-1/2),f ((1-v) • p+v • q)) = _
    rw [show f ((1-v) • p+v • q)=(1-v) • f p+v • f q from inset_on_slice ..]
    exact sliceAff ..
  · filter_upwards [segments,localBox] with s seen safe
    refine ⟨safe,?_⟩
    intro z y _
    let c := slice z
    let u := e*(1-2*(c:ℝ))
    let i := v₀+shift s+u
    let v := (w+u)/g s
    obtain ⟨ii,vv,left,right⟩ := seen c
    have lookup (p q : Space) (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1) (Y : ℂ)
        (E : chart s (edge p q m) = inset h (k s) hp (z.val,Y))
        (hits : ∀ c : Time, ∃ t, (chart s (edge p q t)).1 = c.val) :
        box s (z.val,y) ∈ edge p q '' Icc 0 1 ↔ y=Y := by
      have inj := affine_chord_injective (chart s) p q (aff s p q) hits
      have atBox : chart s (box s (z.val,y)) = inset h (k s) hp (z.val,y) :=
        (chart s).apply_symm_apply _
      constructor
      · rintro ⟨t,_,ht⟩
        have H := (congrArg (chart s) ht).trans atBox
        have tm : t = m := inj ((congrArg Prod.fst H).trans (congrArg Prod.fst E).symm)
        subst t
        exact congrArg Prod.snd ((inset h (k s) hp).injective (H.symm.trans E))
      · rintro rfl
        exact ⟨m,Ioo_subset_Icc_self hm,(chart s).injective (E.trans atBox.symm)⟩
    exact ⟨lookup _ _ i ii 0 (left.trans (sec s z).symm)
      (fun c => ⟨_,congrArg Prod.fst (seen c).2.2.1⟩),
      lookup _ _ v vv _ (right.trans (ret s z).symm) (fun c => ⟨_,congrArg Prod.fst (seen c).2.2.2⟩)⟩
  · have small := height.continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show height b ∈ Ioo (-(1/4):ℝ) (1/4) by norm_num [hzero]))
    filter_upwards [models,nhdsWithin_le_nhds small] with s model hsmall
    have sameSign : (0 < height s) ↔ b<s := (div_pos_iff_of_pos_right hp).trans model.1
    have nz : height s ≠ 0 := div_ne_zero model.2.1 hp.ne'
    simpa only [←sameSign] using! crossing_strand_model (abs_lt.mpr hsmall) nz
  · filter_upwards [segments] with s haveSeg
    intro z
    have changeScale : e*(1-2*((slice z):ℝ))=e*h*(1-2*(z:ℝ)) := by dsimp [slice]; ring
    obtain ⟨ii,vv,left,right⟩ := haveSeg (slice z)
    simp only [changeScale] at ii vv left right
    refine ⟨ii,vv,?_,?_⟩
    · apply (chart s).injective
      exact ((chart s).apply_symm_apply _).trans ((sec s z).trans left.symm)
    · apply (chart s).injective
      exact ((chart s).apply_symm_apply _).trans ((ret s z).trans right.symm)

theorem marked_local_chord_box_with_affine_slices (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      (∀ (s z : ℝ) (p q : ℂ) (v : ℝ), box s (z,(1-v) • p+v • q) =
        edge (box s (z,p)) (box s (z,q)) v) ∧
      (∀ p q v, box b ((1-v) • p + v • q) = edge (box b p) (box b q) v) ∧
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      ∃ ρ>0, ∃ shift g : C(ℝ,ℝ), shift b=0 ∧ g b=1 ∧
        ∀ᶠ s in 𝓝 b, ∀ z : Time,
          let i := v₀+shift s+ρ*(1-2*(z:ℝ))
          let v := (w+ρ*(1-2*(z:ℝ)))/g s
          i∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧
          box s (z.val,0)=edge (K.curve l) (K.curve r) i ∧
          box s (z.val,crossingStrand (height s) z)=edge (K.curve a) (K.curve s) v := by
  obtain ⟨box,h,_,rest⟩ := marked_local_chord_box_with_fixed_normal K hv₀ hw hit independent openW contains
  exact ⟨box,h,rest⟩

theorem marked_local_chord_box_at_affine_center (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      (∀ p q v, box b ((1-v) • p + v • q) = edge (box b p) (box b q) v) ∧
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      ∃ ρ>0, ∃ shift g : C(ℝ,ℝ), shift b=0 ∧ g b=1 ∧
        ∀ᶠ s in 𝓝 b, ∀ z : Time,
          let i := v₀+shift s+ρ*(1-2*(z:ℝ))
          let v := (w+ρ*(1-2*(z:ℝ)))/g s
          i∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧
          box s (z.val,0)=edge (K.curve l) (K.curve r) i ∧
          box s (z.val,crossingStrand (height s) z)=edge (K.curve a) (K.curve s) v := by
  obtain ⟨box,h,_,rest⟩ := marked_local_chord_box_with_affine_slices K hv₀ hw hit independent openW contains
  exact ⟨box,h,rest⟩

theorem marked_local_chord_box_at (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      ∃ ρ>0, ∃ shift g : C(ℝ,ℝ), shift b=0 ∧ g b=1 ∧
        ∀ᶠ s in 𝓝 b, ∀ z : Time,
          let i := v₀+shift s+ρ*(1-2*(z:ℝ))
          let v := (w+ρ*(1-2*(z:ℝ)))/g s
          i∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧
          box s (z.val,0)=edge (K.curve l) (K.curve r) i ∧
          box s (z.val,crossingStrand (height s) z)=edge (K.curve a) (K.curve s) v := by
  obtain ⟨box,height,_,rest⟩ := marked_local_chord_box_at_affine_center K hv₀ hw hit independent openW contains
  exact ⟨box,height,rest⟩

theorem local_chord_box_at (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) := by
  obtain ⟨box,height,zero,cf,ci,loc,rel,_⟩ :=
    marked_local_chord_box_at K hv₀ hw hit independent openW contains
  exact ⟨box,height,zero,cf,ci,loc,rel⟩

theorem local_chord_box (K : AnalyticKnot) {a l r b w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) (1/2) ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) :=
  local_chord_box_at K (by constructor <;> norm_num) hw hit independent openW contains

end Trefoil.Tangle
