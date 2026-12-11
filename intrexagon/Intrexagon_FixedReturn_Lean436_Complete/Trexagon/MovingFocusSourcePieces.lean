import TrexagonCompat
import MovingFocusOppositeSlabs
import InscribedTrefoilWithHole
import Trefoil.OsculatingPlane

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

noncomputable def focalHeight (K : AnalyticKnot) (focus : ℝ)
    (height : Space →L[ℝ] ℝ) (v : ℝ) : ℝ :=
  height (K.curve (focus+v)-K.curve focus)

theorem focalHeight_analytic (K : AnalyticKnot) (focus : ℝ)
    (height : Space →L[ℝ] ℝ) (v : ℝ) :
    AnalyticAt ℝ (focalHeight K focus height) v := by
  have shifted : AnalyticAt ℝ (fun x : ℝ => K.curve (focus+x)-K.curve focus) v :=
    ((K.analytic (focus+v) (mem_univ _)).comp
      (analyticAt_const.add analyticAt_id)).sub analyticAt_const
  exact (height.analyticAt _).comp shifted

theorem focalHeight_binormal_order (K : AnalyticKnot) (focus : ℝ)
    (nonzero : torsionNumerator K focus≠0) :
    (focalHeight_analytic K focus
      (binormalForm (deriv K.curve focus) (deriv (deriv K.curve) focus)) 0).order=3 := by
  let v := deriv K.curve
  let w := deriv v
  let N := binormalForm (v focus) (w focus)
  let f (t : ℝ) := N (K.curve t-K.curve focus)
  have af : AnalyticAt ℝ f focus := radial_analytic K focus focus N
  have d₁ : deriv f=fun t => N (v t) := by
    funext t
    exact (N.hasFDerivAt.comp_hasDerivAt t
      ((K.analytic t trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
  have d₂ : deriv (deriv f)=fun t => N (w t) := by
    rw [d₁]
    funext t
    exact (N.hasFDerivAt.comp_hasDerivAt t
      (K.analytic t trivial).deriv.differentiableAt.hasDerivAt).deriv
  have d₃ : deriv (deriv (deriv f)) focus=N (deriv w focus) := by
    rw [d₂]
    exact (N.hasFDerivAt.comp_hasDerivAt focus
      (K.analytic focus trivial).deriv.deriv.differentiableAt.hasDerivAt).deriv
  have form (x : Space) : N x =
      (v focus 1*w focus 2-v focus 2*w focus 1)*x 0 +
      (v focus 2*w focus 0-v focus 0*w focus 2)*x 1 +
      (v focus 0*w focus 1-v focus 1*w focus 0)*x 2 := rfl
  have nv : N (v focus)=0 := by rw [form]; ring
  have nw : N (w focus)=0 := by rw [form]; ring
  have ord : af.order=3 := order_of_first_derivative_term af (n:=3) (by
    intro j hj
    interval_cases j
    · change f focus=0
      simp [f]
    · simpa [iteratedDeriv_succ,iteratedDeriv_zero,d₁] using! nv
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,d₂] using! nw) (by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero,d₃] using! nonzero)
  obtain ⟨g,ag,gn,rep⟩ := af.order_eq_nat_iff.mp ord
  have shift : Tendsto (fun t : ℝ => focus+t) (𝓝 0) (𝓝 focus) := by
    simpa using! (continuous_const.add continuous_id).tendsto (0:ℝ)
  apply (focalHeight_analytic K focus N 0).order_eq_nat_iff.mpr
  refine ⟨fun t => g (focus+t),?_,?_,?_⟩
  · simpa only [add_zero] using! ag.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero focus)
  · simpa only [add_zero] using! gn
  · filter_upwards [shift.eventually rep] with t ht
    simpa only [focalHeight,f,add_sub_cancel_left,sub_zero] using! ht

noncomputable def sourceReturnedPath (K : AnalyticKnot) (focus outer s κ x : ℝ) : Space :=
  if x≤1 then edge (K.curve outer) (K.curve (focus+s)) (κ+(1-κ)*x)
  else K.curve (focus+x*s)

theorem sourceReturnedPath_connector (K : AnalyticKnot) (focus outer s κ : ℝ)
    {x : ℝ} (hx : x≤1) :
    sourceReturnedPath K focus outer s κ x =
      edge (K.curve outer) (K.curve (focus+s)) (κ+(1-κ)*x) := by
  simp [sourceReturnedPath,hx]

theorem sourceReturnedPath_tail (K : AnalyticKnot) (focus outer s κ : ℝ)
    {x : ℝ} (hx : 1≤x) :
    sourceReturnedPath K focus outer s κ x = K.curve (focus+x*s) := by
  rcases hx.eq_or_lt with rfl|lt
  · simp [sourceReturnedPath,edge]
  · simp [sourceReturnedPath,not_le.mpr lt]

theorem sourceReturnedPath_continuous (K : AnalyticKnot) (focus outer s κ : ℝ) :
    Continuous (sourceReturnedPath K focus outer s κ) := by
  have left : Continuous (fun x : ℝ =>
      edge (K.curve outer) (K.curve (focus+s)) (κ+(1-κ)*x)) := by
    unfold edge
    fun_prop
  have right : Continuous (fun x : ℝ => K.curve (focus+x*s)) :=
    (K.analytic.contDiff (n:=1)).continuous.comp (by fun_prop)
  exact left.if_le right continuous_id continuous_const (by
    intro x hx
    change x=1 at hx
    subst x
    simp [edge])

noncomputable def sourceReturnedArc (K : AnalyticKnot) (focus outer s κ : ℝ) : C(Time,Space) :=
  ⟨fun u => sourceReturnedPath K focus outer s κ (2*(u:ℝ)),
    (sourceReturnedPath_continuous K focus outer s κ).comp (by fun_prop)⟩

@[simp] theorem sourceReturnedArc_zero (K : AnalyticKnot) (focus outer s κ : ℝ) :
    sourceReturnedArc K focus outer s κ 0 = edge (K.curve outer) (K.curve (focus+s)) κ := by
  simp [sourceReturnedArc,sourceReturnedPath]

@[simp] theorem sourceReturnedArc_one (K : AnalyticKnot) (focus outer s κ : ℝ) :
    sourceReturnedArc K focus outer s κ 1 = K.curve (focus+2*s) := by
  simp [sourceReturnedArc,sourceReturnedPath]

theorem sourceReturnedPath_height (K : AnalyticKnot) (focus outer κ : ℝ)
    (height : Space →L[ℝ] ℝ) {s : ℝ} (sn : s≠0) (x : ℝ) :
    height (sourceReturnedPath K focus outer s κ x-K.curve focus) =
      returnedHeight (focalHeight K focus height) s
        (height (K.curve outer-K.curve focus)) κ x/s := by
  rw [returnedHeight_div_parameter _ sn]
  by_cases hx : x≤1
  · rw [sourceReturnedPath_connector K focus outer s κ hx,if_pos hx]
    have affine : edge (K.curve outer) (K.curve (focus+s)) (κ+(1-κ)*x)-K.curve focus =
        (1-(κ+(1-κ)*x)) • (K.curve outer-K.curve focus)+
          (κ+(1-κ)*x) • (K.curve (focus+s)-K.curve focus) := by
      unfold edge
      module
    rw [affine,map_add,map_smul,map_smul]
    rfl
  · simp [sourceReturnedPath,hx,focalHeight]

theorem sourceReturnedArc_height (K : AnalyticKnot) (focus outer κ : ℝ)
    (height : Space →L[ℝ] ℝ) {s : ℝ} (sn : s≠0) (u : Time) :
    height (sourceReturnedArc K focus outer s κ u-K.curve focus) =
      returnedHeight (focalHeight K focus height) s
        (height (K.curve outer-K.curve focus)) κ (2*(u:ℝ))/s :=
  sourceReturnedPath_height K focus outer κ height sn _

private theorem unit_double_range {X : Type*} (f : ℝ → X) :
    range (fun u : Time => f (2*(u:ℝ)))=f '' Icc (0:ℝ) 2 := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨2*(u:ℝ),⟨by linarith [u.2.1],by linarith [u.2.2]⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨v/2,by constructor <;> linarith [hv.1,hv.2]⟩,?_⟩
    exact congrArg f (by dsimp; ring)

private theorem connector_parameter_image {κ : ℝ} (hk : κ≤1) :
    (fun x : ℝ => κ+(1-κ)*x) '' Icc 0 1 = Icc κ 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    dsimp only
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hk) hx.1,
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hx.2)]
  · intro k hk'
    exact intermediate_value_Icc zero_le_one (by fun_prop)
      (by simpa using! hk')

private theorem source_parameter_image_nonpos (focus : ℝ) {s : ℝ} (hs : s≤0) :
    (fun x : ℝ => focus+x*s) '' Icc 1 2=Icc (focus+2*s) (focus+s) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    dsimp only
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) hs,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) hs]
  · intro y hy
    exact intermediate_value_Icc' (by norm_num : (1:ℝ)≤2) (by fun_prop)
      (by simpa using! hy)

private theorem source_parameter_image_nonneg (focus : ℝ) {s : ℝ} (hs : 0≤s) :
    (fun x : ℝ => focus+x*s) '' Icc 1 2=Icc (focus+s) (focus+2*s) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    dsimp only
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) hs,
      mul_nonneg (sub_nonneg.mpr hx.2) hs]
  · intro y hy
    exact intermediate_value_Icc (by norm_num : (1:ℝ)≤2) (by fun_prop)
      (by simpa using! hy)

private theorem sourceReturnedPath_connector_image (K : AnalyticKnot)
    (focus outer s : ℝ) {κ : ℝ} (hk : κ≤1) :
    sourceReturnedPath K focus outer s κ '' Icc 0 1 =
      edge (K.curve outer) (K.curve (focus+s)) '' Icc κ 1 := by
  calc
    _ = (fun x => edge (K.curve outer) (K.curve (focus+s)) (κ+(1-κ)*x)) '' Icc 0 1 :=
      image_congr (fun x hx => sourceReturnedPath_connector K focus outer s κ hx.2)
    _ = _ := by rw [←image_image,connector_parameter_image hk]

theorem sourceReturnedArc_range_nonpos (K : AnalyticKnot) (focus outer : ℝ)
    {s κ : ℝ} (hs : s≤0) (hk : κ≤1) :
    range (sourceReturnedArc K focus outer s κ) =
      edge (K.curve outer) (K.curve (focus+s)) '' Icc κ 1 ∪
        K.curve '' Icc (focus+2*s) (focus+s) := by
  change range (fun u : Time => sourceReturnedPath K focus outer s κ (2*(u:ℝ)))=_
  rw [unit_double_range,
    ←Icc_union_Icc_eq_Icc (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)≤2),
    image_union,sourceReturnedPath_connector_image K focus outer s hk]
  congr 1
  calc
    _ = (fun x => K.curve (focus+x*s)) '' Icc 1 2 :=
      image_congr (fun x hx => sourceReturnedPath_tail K focus outer s κ hx.1)
    _ = _ := by rw [←image_image,source_parameter_image_nonpos focus hs]

theorem sourceReturnedArc_range_nonneg (K : AnalyticKnot) (focus outer : ℝ)
    {s κ : ℝ} (hs : 0≤s) (hk : κ≤1) :
    range (sourceReturnedArc K focus outer s κ) =
      edge (K.curve outer) (K.curve (focus+s)) '' Icc κ 1 ∪
        K.curve '' Icc (focus+s) (focus+2*s) := by
  change range (fun u : Time => sourceReturnedPath K focus outer s κ (2*(u:ℝ)))=_
  rw [unit_double_range,
    ←Icc_union_Icc_eq_Icc (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)≤2),
    image_union,sourceReturnedPath_connector_image K focus outer s hk]
  congr 1
  calc
    _ = (fun x => K.curve (focus+x*s)) '' Icc 1 2 :=
      image_congr (fun x hx => sourceReturnedPath_tail K focus outer s κ hx.1)
    _ = _ := by rw [←image_image,source_parameter_image_nonneg focus hs]

private theorem full_edge_reverse (A B : Space) :
    edge B A '' Icc 0 1=edge A B '' Icc 0 1 := by
  ext x
  constructor
  all_goals
    rintro ⟨u,hu,rfl⟩
    refine ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
    unfold edge
    module

theorem closedArc_earlier_factorization (K : AnalyticKnot) (focus a : ℝ)
    {s κ : ℝ} (hs : s≤0) (ha : a≤focus+2*s) (hk : κ∈Icc (0:ℝ) 1) :
    OneHole.closedArc K a (focus+s) =
      range (sourceReturnedArc K focus a s κ) ∪
        (K.curve '' Icc a (focus+2*s) ∪
          edge (K.curve a) (K.curve (focus+s)) '' Icc 0 κ) := by
  rw [OneHole.closedArc,shortcut,full_edge_reverse,sourceReturnedArc_range_nonpos K focus a hs hk.2]
  have source : Icc a (focus+s)=Icc a (focus+2*s) ∪ Icc (focus+2*s) (focus+s) :=
    (Icc_union_Icc_eq_Icc ha (by linarith)).symm
  have connector : Icc (0:ℝ) 1=Icc 0 κ ∪ Icc κ 1 := (Icc_union_Icc_eq_Icc hk.1 hk.2).symm
  rw [source,connector,image_union,image_union]
  ac_rfl

theorem closedArc_later_factorization (K : AnalyticKnot) (focus b : ℝ)
    {s κ : ℝ} (hs : 0≤s) (hb : focus+2*s≤b) (hk : κ∈Icc (0:ℝ) 1) :
    OneHole.closedArc K (focus+s) b =
      range (sourceReturnedArc K focus b s κ) ∪
        (K.curve '' Icc (focus+2*s) b ∪
          edge (K.curve b) (K.curve (focus+s)) '' Icc 0 κ) := by
  rw [OneHole.closedArc,shortcut,sourceReturnedArc_range_nonneg K focus b hs hk.2]
  have source : Icc (focus+s) b=Icc (focus+s) (focus+2*s) ∪ Icc (focus+2*s) b :=
    (Icc_union_Icc_eq_Icc (by linarith) hb).symm
  have connector : Icc (0:ℝ) 1=Icc 0 κ ∪ Icc κ 1 := (Icc_union_Icc_eq_Icc hk.1 hk.2).symm
  rw [source,connector,image_union,image_union]
  ac_rfl

end Trefoil.MovingFocus
