import TrexagonCompat
import SupportedProfileMotion

namespace Trefoil.Tangle.RectanglePush
open Set Filter Metric Planar
open scoped Topology
noncomputable section

noncomputable def point (z u : ℝ) : Space := !₂[z,u,0]
noncomputable def rectangle (q : ℝ) : Set Space :=
  {x | x 2=0 ∧ x 0∈Icc (0:ℝ) 1 ∧ x 1∈Icc (0:ℝ) q}
noncomputable def base : Set Space := (fun z : ℝ => point z 0) '' Icc (0:ℝ) 1
noncomputable def upperBoundary (q : ℝ) : Set Space :=
  (fun u : ℝ => point 0 u) '' Icc (0:ℝ) q ∪
  (fun z : ℝ => point z q) '' Icc (0:ℝ) 1 ∪
  (fun u : ℝ => point 1 u) '' Icc (0:ℝ) q

noncomputable def clamp (u : ℝ) : ℝ := max 0 (min 1 u)
private theorem clamp_bounds (u : ℝ) : 0≤clamp u ∧ clamp u≤1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
private theorem clamp_eq {u : ℝ} (h : u∈Icc (0:ℝ) 1) : clamp u=u := by
  simp [clamp,min_eq_right h.2,max_eq_right h.1]
private theorem denominator_pos (u : ℝ) : 0<1-clamp u/2 := by
  linarith [(clamp_bounds u).2]

noncomputable def shear : Space ≃ₜ Space where
  toFun x := !₂[(1-clamp (x 1)/2)*x 0+clamp (x 1)/4,x 1,x 2]
  invFun x := !₂[(x 0-clamp (x 1)/4)/(1-clamp (x 1)/2),x 1,x 2]
  left_inv x := by
    ext i
    fin_cases i
    · change ((1-clamp (x 1)/2)*x 0+clamp (x 1)/4-clamp (x 1)/4)/
        (1-clamp (x 1)/2)=x 0
      rw [add_sub_cancel_right,mul_div_cancel_left₀ _ (denominator_pos (x 1)).ne']
    · rfl
    · rfl
  right_inv x := by
    ext i
    fin_cases i
    · change (1-clamp (x 1)/2)*((x 0-clamp (x 1)/4)/(1-clamp (x 1)/2))+
        clamp (x 1)/4=x 0
      rw [mul_div_cancel₀ _ (denominator_pos (x 1)).ne']
      ring
    · rfl
    · rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [clamp] <;> fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · have cn : Continuous (fun x : Space => x 0 - clamp (x 1)/4) := by
        dsimp only [clamp]; fun_prop
      have cd : Continuous (fun x : Space => 1-clamp (x 1)/2) := by
        dsimp only [clamp]; fun_prop
      exact cn.div cd (fun x => (denominator_pos (x 1)).ne')
    · exact (EuclideanSpace.proj 1).continuous
    · exact (EuclideanSpace.proj 2).continuous

theorem shear_point {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (z : ℝ) :
    shear (point z u)=point ((1-u/2)*z+u/4) u := by
  simp [shear,point,clamp_eq hu]

theorem shear_base_line (z : ℝ) : shear (point z 0)=point z 0 := by
  simpa using! shear_point (by constructor <;> norm_num : (0:ℝ)∈Icc (0:ℝ) 1) z

noncomputable def profile (q : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => max 0 (min q (min (2*(x+1)) (2*(1-x)))),by fun_prop⟩

private theorem profile_bounds {q : ℝ} (qp : 0≤q) (x : ℝ) :
    0≤profile q x ∧ profile q x≤q :=
  ⟨le_max_left ..,max_le qp (min_le_left ..)⟩

private theorem profile_on_interval {q x : ℝ} (qp : 0≤q) (hx : x∈Icc (-1:ℝ) 1) :
    profile q x=min q (min (2*(x+1)) (2*(1-x))) := by
  apply max_eq_right
  exact le_min qp (le_min (show 0 ≤ 2*(x+1) by linarith [hx.1]) (show 0 ≤ 2*(1-x) by linarith [hx.2]))

private theorem profile_off {q x : ℝ} (hx : x∉Icc (-1:ℝ) 1) : profile q x=0 := by
  apply max_eq_left
  simp only [mem_Icc,not_and_or,not_le] at hx
  rcases hx with left|right
  · exact (min_le_right ..).trans ((min_le_left ..).trans (show 2*(x+1) ≤ 0 by linarith))
  · exact (min_le_right ..).trans ((min_le_right ..).trans (show 2*(1-x) ≤ 0 by linarith))

private noncomputable def origin : Space := point (1/2) 0
private noncomputable def horizontal : Space := point (1/2) 0
private noncomputable def vertical : Space := point 0 1
private noncomputable def projection : Space →L[ℝ] ℝ := (2:ℝ) • EuclideanSpace.proj 0

private theorem projection_horizontal : projection horizontal=1 := by norm_num [projection,horizontal,point]
private theorem projection_vertical : projection vertical=0 := by norm_num [projection,vertical,point]
private theorem arc_point (f : ℝ → ℝ) (x : ℝ) :
    profileArc origin horizontal vertical f x=point ((x+1)/2) (f x) := by
  ext i
  fin_cases i <;> simp [profileArc,origin,horizontal,vertical,point] <;> ring

private theorem profile_upper_bounds {q x : ℝ} (qp : 0≤q) (hx : x∈Icc (-1:ℝ) 1) :
    profile q x≤2*(x+1) ∧ profile q x≤2*(1-x) := by
  rw [profile_on_interval qp hx]
  exact ⟨(min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..)⟩

private theorem point_in_rectangle {q z u : ℝ} (hz : z∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) q) :
    point z u∈rectangle q := ⟨rfl,hz,hu⟩

private theorem under_graph {q x u : ℝ} (hq : q∈Icc (0:ℝ) 1)
    (hx : x∈Icc (-1:ℝ) 1) (hu : u∈Icc (0:ℝ) (profile q x)) :
    point ((x+1)/2) u∈shear '' rectangle q := by
  have ub := profile_upper_bounds hq.1 hx
  have uq := hu.2.trans (profile_bounds hq.1 x).2
  have uone := uq.trans hq.2
  have dp : 0<1-u/2 := by linarith
  let z := ((x+1)/2-u/4)/(1-u/2)
  have zi : z∈Icc (0:ℝ) 1 := by
    constructor
    · apply div_nonneg _ dp.le
      linarith [hu.2.trans ub.1]
    · apply (div_le_one dp).mpr
      linarith [hu.2.trans ub.2]
  refine ⟨point z u,point_in_rectangle zi ⟨hu.1,uq⟩,?_⟩
  rw [shear_point ⟨hu.1,uone⟩]
  congr 1
  dsimp [z]
  rw [mul_div_cancel₀ _ dp.ne']
  ring

private theorem profile_strip_subset {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    profileStrip origin horizontal vertical (0:C(ℝ,ℝ)) (profile q) (-1) 1 ⊆
      shear '' rectangle q := by
  rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
  change profileArc origin horizontal vertical (fun y => (1-t)*0+t*profile q y) x∈_
  rw [arc_point]
  change point ((x+1)/2) ((1-t)*0+t*profile q x)∈_
  rw [mul_zero,zero_add]
  apply under_graph hq hx
  exact ⟨mul_nonneg ht.1 (profile_bounds hq.1 x).1,
    mul_le_of_le_one_left (profile_bounds hq.1 x).1 ht.2⟩

private theorem base_as_profile :
    profileArc origin horizontal vertical (0:C(ℝ,ℝ)) '' Icc (-1:ℝ) 1=base := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [arc_point]
    exact ⟨(x+1)/2,⟨by linarith [hx.1],by linarith [hx.2]⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨2*z-1,⟨by linarith [hz.1],by linarith [hz.2]⟩,?_⟩
    rw [arc_point]
    change point ((2*z-1+1)/2) (0:ℝ)=point z 0
    congr 1
    ring

private theorem left_profile {q u : ℝ} (hq : q∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) q) :
    profile q (u/2-1)=u := by
  have hx : u/2-1∈Icc (-1:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2,hq.2]⟩
  rw [profile_on_interval hq.1 hx]
  have e : 2*(u/2-1+1)=u := by ring
  have cap : min u (2*(1-(u/2-1)))=u := min_eq_left (by linarith [hu.2,hq.2])
  rw [e,cap,min_eq_right hu.2]

private theorem right_profile {q u : ℝ} (hq : q∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) q) :
    profile q (1-u/2)=u := by
  have hx : 1-u/2∈Icc (-1:ℝ) 1 := ⟨by linarith [hu.2,hq.2],by linarith [hu.1]⟩
  rw [profile_on_interval hq.1 hx]
  have e : 2*(1-(1-u/2))=u := by ring
  have cap : min (2*(1-u/2+1)) u=u := min_eq_right (by linarith [hu.2,hq.2])
  rw [e,cap,min_eq_right hu.2]

theorem shear_upperBoundary {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    shear '' upperBoundary q=
      profileArc origin horizontal vertical (profile q) '' Icc (-1:ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨_,((⟨u,hu,rfl⟩|⟨z,hz,rfl⟩)|⟨u,hu,rfl⟩),rfl⟩
    · refine ⟨u/2-1,⟨by linarith [hu.1],by linarith [hu.2,hq.2]⟩,?_⟩
      rw [arc_point,left_profile hq hu,shear_point ⟨hu.1,hu.2.trans hq.2⟩]
      congr 1
      ring
    · let x := 2*((1-q/2)*z+q/4)-1
      have pos : 0≤1-q/2 := by linarith [hq.2]
      have lo := mul_nonneg pos hz.1
      have hi := mul_le_of_le_one_right pos hz.2
      have hx : x∈Icc (-1:ℝ) 1 := by dsimp [x]; constructor <;> linarith [hq.1]
      have value : profile q x=q := by
        rw [profile_on_interval hq.1 hx,min_eq_left]
        apply le_min <;> dsimp [x] <;> linarith
      refine ⟨x,hx,?_⟩
      rw [arc_point,value,shear_point hq]
      congr 1
      dsimp [x]
      ring
    · refine ⟨1-u/2,⟨by linarith [hu.2,hq.2],by linarith [hu.1]⟩,?_⟩
      rw [arc_point,right_profile hq hu,shear_point ⟨hu.1,hu.2.trans hq.2⟩]
      congr 1
      ring
  · rintro ⟨x,hx,rfl⟩
    rw [arc_point]
    have vals : profile q x=q ∨ profile q x=2*(x+1) ∨ profile q x=2*(1-x) := by
      rw [profile_on_interval hq.1 hx]
      by_cases top : q≤min (2*(x+1)) (2*(1-x))
      · exact Or.inl (min_eq_left top)
      · rw [min_eq_right (le_of_not_ge top)]
        by_cases left : 2*(x+1)≤2*(1-x)
        · exact Or.inr (Or.inl (min_eq_left left))
        · exact Or.inr (Or.inr (min_eq_right (le_of_not_ge left)))
    have bounded := profile_bounds hq.1 x
    have limits := profile_upper_bounds hq.1 hx
    rcases vals with top|left|right
    · have dp : 0<1-q/2 := by linarith [hq.2]
      let z := ((x+1)/2-q/4)/(1-q/2)
      have hz : z∈Icc (0:ℝ) 1 := by
        constructor
        · apply div_nonneg _ dp.le
          linarith [top ▸ limits.1]
        · apply (div_le_one dp).mpr
          linarith [top ▸ limits.2]
      refine ⟨point z q,Or.inl (Or.inr ⟨z,hz,rfl⟩),?_⟩
      rw [shear_point hq,top]
      congr 1
      dsimp [z]
      rw [mul_div_cancel₀ _ dp.ne']
      ring
    · refine ⟨point 0 (profile q x),Or.inl (Or.inl ⟨_,bounded,rfl⟩),?_⟩
      rw [shear_point ⟨bounded.1,bounded.2.trans hq.2⟩]
      congr 1
      rw [left]
      ring
    · refine ⟨point 1 (profile q x),Or.inr ⟨_,bounded,rfl⟩,?_⟩
      rw [shear_point ⟨bounded.1,bounded.2.trans hq.2⟩]
      congr 1
      rw [right]
      ring

noncomputable def baseTails : Set Space :=
  {x | x 1=0 ∧ x 2=0 ∧ (x 0≤0 ∨ 1≤x 0)}

private theorem profile_zero_outside_open {q x : ℝ} (hx : x≤-1 ∨ 1≤x) : profile q x=0 := by
  apply max_eq_left
  rcases hx with left|right
  · exact (min_le_right ..).trans ((min_le_left ..).trans (show 2*(x+1) ≤ 0 by linarith))
  · exact (min_le_right ..).trans ((min_le_right ..).trans (show 2*(1-x) ≤ 0 by linarith))

theorem disk_push {q : ℝ} (hq : q∈Icc (0:ℝ) 1) {R : Set Space}
    (closed : IsClosed R) (clear : Disjoint (rectangle q) R) :
    AmbientIsotopicFixing (R ∪ baseTails) base (upperBoundary q) := by
  have first : shear '' base=base := by
    rw [base,image_image]
    exact image_congr (fun z _ => shear_base_line z)
  have mappedClear : Disjoint
      (profileStrip origin horizontal vertical (0:C(ℝ,ℝ)) (profile q) (-1) 1)
      (shear '' R) :=
    ((disjoint_image_iff shear.injective).mpr clear).mono_left (profile_strip_subset hq)
  have iso := profile_interpolation_isotopy_supported origin horizontal vertical projection
    projection_horizontal projection_vertical (0:C(ℝ,ℝ)) (profile q) (-1) 1 q hq.1
    (fun x => by
      change |profile q x-0|≤q
      rw [sub_zero,abs_of_nonneg (profile_bounds hq.1 x).1]
      exact (profile_bounds hq.1 x).2)
    (fun x hx => by change (0:ℝ)=profile q x; exact (profile_off hx).symm)
    (shear.isClosedMap _ closed) mappedClear
  obtain ⟨F,cf,ci,start,fixed,finish⟩ := iso
  rw [base_as_profile,←shear_upperBoundary hq] at finish
  let J (t : Time) := shear.trans ((F t).trans shear.symm)
  have forward : Continuous (fun z : Time × Space => J z.1 z.2) :=
    shear.symm.continuous.comp (cf.comp
      (continuous_fst.prodMk (shear.continuous.comp continuous_snd)))
  have backward : Continuous (fun z : Time × Space => (J z.1).symm z.2) :=
    shear.symm.continuous.comp (ci.comp
      (continuous_fst.prodMk (shear.continuous.comp continuous_snd)))
  refine ⟨J,forward,backward,?_,?_,?_⟩
  · intro x
    change shear.symm (F 0 (shear x))=x
    rw [start,shear.symm_apply_apply]
  · intro t x hx
    change shear.symm (F t (shear x))=x
    have keep : shear x∈shear '' R ∪
        {y | (0:C(ℝ,ℝ)) (projection y-projection origin)=profile q (projection y-projection origin)} := by
      rcases hx with original|tail
      · exact Or.inl (mem_image_of_mem _ original)
      · refine Or.inr ?_
        have same : shear x=x := by
          ext i
          fin_cases i <;> simp [shear,clamp,tail.1]
        rw [same]
        change (0:ℝ)=profile q (projection x-projection origin)
        have px : projection x-projection origin=2*x 0-1 := by
          norm_num [projection,origin,point]
        rw [px]
        apply (profile_zero_outside_open _).symm
        rcases tail.2.2 with left|right
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    rw [fixed t _ keep,shear.symm_apply_apply]
  · change (shear.symm ∘ (F 1 ∘ shear)) '' base=upperBoundary q
    rw [image_comp,image_comp,first,finish,image_image]
    simp

theorem disk_push_attached {q : ℝ} (hq : q∈Icc (0:ℝ) 1) {R outside : Set Space}
    (closed : IsClosed R) (clear : Disjoint (rectangle q) R)
    (contained : outside⊆R ∪ baseTails) :
    AmbientIsotopic (outside ∪ base) (outside ∪ upperBoundary q) := by
  obtain ⟨H,cf,ci,start,fixed,finish⟩ := disk_push hq closed clear
  refine ⟨H,cf,ci,start,?_⟩
  have keep : H 1 '' outside=outside := by
    simpa using! (image_congr (f:=⇑(H 1)) (g:=id) (fun x hx => fixed 1 x (contained hx)))
  change H 1 '' (outside ∪ base)=outside ∪ upperBoundary q
  rw [image_union,keep,finish]

end
end Trefoil.Tangle.RectanglePush
