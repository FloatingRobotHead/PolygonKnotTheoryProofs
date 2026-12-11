import TrexagonCompat
import SmoothPhysicalCrossingChart

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
open private affine_chord_injective from Trefoil.LocalCrossingBox

set_option maxHeartbeats 1600000 in

theorem marked_local_chord_box_smooth_at_with_fixed_normal (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      (∃ n : Space, ∀ (s z y : ℝ), box s (z,⟨0,y⟩)=box s (z,0)+y • n) ∧
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ s, ContDiff ℝ 1 (box s) ∧ ContDiff ℝ 1 (box s).symm) ∧
      (∀ s x y v, ((box s).symm (edge x y v)).1=
        (1-v)*((box s).symm x).1+v*((box s).symm y).1) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      (∀ p q t, box b ((1-t) • p+t • q) = edge (box b p) (box b q) t) ∧
      (∃ linear : ℝ → ((ℝ × ℂ) ≃L[ℝ] Space),
        Continuous (fun p : ℝ × (ℝ × ℂ) => linear p.1 p.2) ∧
        Continuous (fun p : ℝ × Space => (linear p.1).symm p.2) ∧
        ∀ (s z : ℝ) (y : ℂ),
        box s (z,y)=box s (1/2,0)+
          linear s (z-1/2,meridianShear (2*height s*(1-2*z)) y)) ∧
      ∃ ρ>0, ∃ shift g : C(ℝ,ℝ), shift b=0 ∧ g b=1 ∧
        (∀ (s z : ℝ), box s (z,0)=edge (K.curve l) (K.curve r)
          (v₀+shift s+ρ*(1-2*z))) ∧
        (∀ (s z : ℝ) (y : ℂ) (u : ℝ), box s (z,u • y)=
          edge (box s (z,0)) (box s (z,y)) u) ∧
        ∀ᶠ s in 𝓝 b, ∀ z : Time,
          let i := v₀+shift s+ρ*(1-2*(z:ℝ))
          let v := (w+ρ*(1-2*(z:ℝ)))/g s
          i∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧
          box s (z.val,0)=edge (K.curve l) (K.curve r) i ∧
          box s (z.val,crossingStrand (height s) z)=edge (K.curve a) (K.curve s) v := by
  obtain ⟨chart,e,shift,g,k,he,sb,gb,kb,forward,back,⟨n,normal⟩,smooth,axis,width,aff,segments,models,central,linear,linearForward,linearInverse,linearForm⟩ :=
    actual_chord_tangles_smooth_at_with_fixed_normal K hv₀ hw hit independent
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
  let box (s : ℝ) := (ribbonInset h (k s) hp).trans (chart s).symm
  let height : C(ℝ,ℝ) := ⟨fun s => k s/h,k.continuous.div_const h⟩
  have hzero : height b = 0 := by simp [height,kb]
  have fam := ribbonInset_family h hp k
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
    have coord : ribbonInset h (k b) hp y = (1/2+h*(y.1-1/2),h • y.2) := by
      refine Prod.ext ?_ ?_
      · rfl
      apply Complex.ext <;> simp [ribbonInset,kb,Complex.real_smul]
    change dist (ribbonInset h (k b) hp y) ((1/2:ℝ),(0:ℂ)) < δ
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
  have sec (s) (z : Time) : ribbonInset h (k s) hp (z.val,0) = ((slice z).val,0) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Complex.ext <;> simp [ribbonInset]
  have ret (s) (z : Time) : ribbonInset h (k s) hp (z.val,crossingStrand (height s) z) =
      ((slice z).val,crossingStrand (k s) (slice z)) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Complex.ext <;> dsimp [ribbonInset,crossingStrand,slice,height] <;> field_simp [hp.ne'] <;> ring
  have front (s : ℝ) (x y : Space) (v : ℝ) : ((box s).symm (edge x y v)).1=
      (1-v)*((box s).symm x).1+v*((box s).symm y).1 := by
    change 1/2+((chart s (edge x y v)).1-1/2)/h=
      (1-v)*(1/2+((chart s x).1-1/2)/h)+v*(1/2+((chart s y).1-1/2)/h)
    rw [aff]
    ring
  let scaling : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    (LinearEquiv.smulOfNeZero ℝ (ℝ × ℂ) h hp.ne').toContinuousLinearEquiv
  let scaled (s : ℝ) : (ℝ × ℂ) ≃L[ℝ] Space := scaling.trans (linear s)
  have scaledForward : Continuous (fun p : ℝ × (ℝ × ℂ) => scaled p.1 p.2) :=
    linearForward.comp (continuous_fst.prodMk (scaling.continuous.comp continuous_snd))
  have scaledInverse : Continuous (fun p : ℝ × Space => (scaled p.1).symm p.2) :=
    scaling.symm.continuous.comp linearInverse
  have scaledForm (s z : ℝ) (y : ℂ) : box s (z,y)=box s (1/2,0)+
      scaled s (z-1/2,meridianShear (2*height s*(1-2*z)) y) := by
    have center : ribbonInset h (k s) hp (1/2,0)=(1/2,0) := by
      apply Prod.ext
      · simp [ribbonInset]
      · apply Complex.ext <;> simp [ribbonInset]
    change (chart s).symm (ribbonInset h (k s) hp (z,y))=
      (chart s).symm (ribbonInset h (k s) hp (1/2,0))+
        linear s (h • (z-1/2,meridianShear (2*(k s/h)*(1-2*z)) y))
    rw [center,linearForm,ribbonInset_normal_form]
  have bsmooth : ∀ s, ContDiff ℝ 1 (box s) ∧ ContDiff ℝ 1 (box s).symm := by
    intro s
    have hs := ribbonInset_smooth h (k s) hp
    exact ⟨(smooth s).2.comp hs.1,hs.2.comp (smooth s).1⟩
  have baxis (s z : ℝ) : box s (z,0)=edge (K.curve l) (K.curve r)
      (v₀+shift s+e*h*(1-2*z)) := by
    have sec' : ribbonInset h (k s) hp (z,0) = (1/2+h*(z-1/2),0) := by
      refine Prod.ext rfl ?_
      apply Complex.ext <;> simp [ribbonInset]
    have changeScale : e*(1-2*(1/2+h*(z-1/2)))=e*h*(1-2*z) := by ring
    apply (chart s).injective
    change chart s ((chart s).symm (ribbonInset h (k s) hp (z,0))) = _
    rw [Homeomorph.apply_symm_apply,sec']
    simpa only [changeScale] using! (axis s (1/2+h*(z-1/2))).symm
  have bwidth (s z : ℝ) (y : ℂ) (u : ℝ) : box s (z,u • y)=
      edge (box s (z,0)) (box s (z,y)) u := by
    have sec' : ribbonInset h (k s) hp (z,0)=(1/2+h*(z-1/2),0) := by
      refine Prod.ext rfl ?_
      apply Complex.ext <;> simp [ribbonInset]
    change (chart s).symm (ribbonInset h (k s) hp (z,u • y))=
      edge ((chart s).symm (ribbonInset h (k s) hp (z,0)))
        ((chart s).symm (ribbonInset h (k s) hp (z,y))) u
    rw [ribbonInset_fiber,sec']
    exact width s (1/2+h*(z-1/2)) (ribbonInset h (k s) hp (z,y)).2 u
  have normalBox : ∃ n : Space, ∀ (s z y : ℝ),
      box s (z,⟨0,y⟩)=box s (z,0)+y • n := by
    refine ⟨h • n,?_⟩
    intro s z y
    have convert! (v : ℝ) : ribbonInset h (k s) hp (z,⟨0,v⟩)=(1/2+h*(z-1/2),⟨0,h*v⟩) := by
      refine Prod.ext ?_ ?_
      · rfl
      apply Complex.ext <;> simp [ribbonInset]
    change (chart s).symm (ribbonInset h (k s) hp (z,⟨0,y⟩)) =
      (chart s).symm (ribbonInset h (k s) hp (z,⟨0,0⟩)) + y • h • n
    rw [convert!,convert!,mul_zero,normal,smul_smul,mul_comm y h]
    rfl
  refine ⟨box,height,normalBox,hzero,cf,ci,bsmooth,front,?_,?_,?_,⟨scaled,scaledForward,scaledInverse,scaledForm⟩,e*h,mul_pos he hp,shift,g,sb,gb,baxis,bwidth,?_⟩
  · filter_upwards [segments,localBox] with s seen safe
    refine ⟨safe,?_⟩
    intro z y _
    let c := slice z
    let u := e*(1-2*(c:ℝ))
    let i := v₀+shift s+u
    let v := (w+u)/g s
    obtain ⟨ii,vv,left,right⟩ := seen c
    have lookup (p q : Space) (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1) (Y : ℂ)
        (E : chart s (edge p q m) = ribbonInset h (k s) hp (z.val,Y))
        (hits : ∀ c : Time, ∃ t, (chart s (edge p q t)).1 = c.val) :
        box s (z.val,y) ∈ edge p q '' Icc 0 1 ↔ y=Y := by
      have inj := affine_chord_injective (chart s) p q (aff s p q) hits
      have atBox : chart s (box s (z.val,y)) = ribbonInset h (k s) hp (z.val,y) :=
        (chart s).apply_symm_apply _
      constructor
      · rintro ⟨t,_,ht⟩
        have H := (congrArg (chart s) ht).trans atBox
        have tm : t = m := inj ((congrArg Prod.fst H).trans (congrArg Prod.fst E).symm)
        subst t
        exact congrArg Prod.snd ((ribbonInset h (k s) hp).injective (H.symm.trans E))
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
  · intro p q t
    apply (chart b).injective
    rw [central]
    change (chart b) ((chart b).symm (ribbonInset h (k b) hp ((1-t) • p+t • q))) =
      (1-t) • (chart b) ((chart b).symm (ribbonInset h (k b) hp p)) +
        t • (chart b) ((chart b).symm (ribbonInset h (k b) hp q))
    simp only [Homeomorph.apply_symm_apply,kb]
    exact ribbonInset_affine_zero h hp p q t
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

theorem marked_local_chord_box_smooth_at (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ s, ContDiff ℝ 1 (box s) ∧ ContDiff ℝ 1 (box s).symm) ∧
      (∀ s x y v, ((box s).symm (edge x y v)).1=
        (1-v)*((box s).symm x).1+v*((box s).symm y).1) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      (∀ p q t, box b ((1-t) • p+t • q) = edge (box b p) (box b q) t) ∧
      (∃ linear : ℝ → ((ℝ × ℂ) ≃L[ℝ] Space),
        Continuous (fun p : ℝ × (ℝ × ℂ) => linear p.1 p.2) ∧
        Continuous (fun p : ℝ × Space => (linear p.1).symm p.2) ∧
        ∀ (s z : ℝ) (y : ℂ),
        box s (z,y)=box s (1/2,0)+
          linear s (z-1/2,meridianShear (2*height s*(1-2*z)) y)) ∧
      ∃ ρ>0, ∃ shift g : C(ℝ,ℝ), shift b=0 ∧ g b=1 ∧
        (∀ (s z : ℝ), box s (z,0)=edge (K.curve l) (K.curve r)
          (v₀+shift s+ρ*(1-2*z))) ∧
        (∀ (s z : ℝ) (y : ℂ) (u : ℝ), box s (z,u • y)=
          edge (box s (z,0)) (box s (z,y)) u) ∧
        ∀ᶠ s in 𝓝 b, ∀ z : Time,
          let i := v₀+shift s+ρ*(1-2*(z:ℝ))
          let v := (w+ρ*(1-2*(z:ℝ)))/g s
          i∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧
          box s (z.val,0)=edge (K.curve l) (K.curve r) i ∧
          box s (z.val,crossingStrand (height s) z)=edge (K.curve a) (K.curve s) v := by
  obtain ⟨box,height,_,rest⟩ :=
    marked_local_chord_box_smooth_at_with_fixed_normal K hv₀ hw hit independent openW contains
  exact ⟨box,height,rest⟩

end Trefoil.Tangle
