import TrexagonCompat
import GoodPlaneExtraction
import Trefoil.DisplacedContraction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Trefoil.EndpointBall
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section

abbrev UnitDir := sphere (0 : Space) 1
private noncomputable def sq (u : Space) : ℝ := ⟪u,u⟫
private noncomputable def invV (u : Space) := (sq u)⁻¹ • u
private theorem sq_eq (u : Space) : sq u=‖u‖^2 := real_inner_self_eq_norm_sq _
private theorem sq_ne {u : Space} (h : u≠0) : sq u≠0 := by rw [sq_eq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
private theorem inv_sq {u : Space} (h : u≠0) : sq (invV u)=(sq u)⁻¹ := by
  simp only [sq,invV,real_inner_smul_left,real_inner_smul_right]
  have hn : ⟪u,u⟫≠0 := sq_ne h
  field_simp
private theorem invert_twice {u : Space} (h : u≠0) : invV (invV u)=u := by
  unfold invV; rw [show sq ((sq u)⁻¹ • u)=(sq u)⁻¹ from inv_sq h,inv_inv,smul_smul]
  simp [sq_ne h]
private theorem unit_sq (x : UnitDir) : sq x=1 := by rw [sq_eq,norm_eq_of_mem_sphere x]; norm_num
private theorem sh (n x : UnitDir) : 2*⟪(x:Space)-n,(n:Space)⟫ = -sq ((x:Space)-n) := by
  have a := unit_sq x
  have b := unit_sq n
  simp only [sq,inner_sub_left,inner_sub_right,real_inner_comm (n:Space) (x:Space)] at *
  linarith
private theorem inv_height (n x : UnitDir) (h : (x:Space)≠n) :
    ⟪invV ((x:Space)-n),(n:Space)⟫= -(1/2:ℝ) := by
  rw [invV,real_inner_smul_left]
  have hh := sh n x
  rw [←div_eq_inv_mul]
  apply (div_eq_iff (sq_ne (sub_ne_zero.mpr h))).mpr
  linarith
private theorem tangent_inv (n : UnitDir) {w : Space} (h : ⟪w,(n:Space)⟫= -(1/2:ℝ)) :
    (n:Space)+invV w∈sphere (0 : Space) 1 := by
  have nw : w≠0 := by rintro rfl; norm_num at h
  have sqsum : sq ((n:Space)+invV w)=1 := by
    have v := unit_sq n
    change ⟪(n:Space)+invV w,(n:Space)+invV w⟫=1
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm (invV w) (n:Space),
      show ⟪(n:Space),(n:Space)⟫=1 from v,show ⟪invV w,invV w⟫=_ from inv_sq nw,
      invV,real_inner_smul_left,h]
    ring
  rw [sq_eq] at sqsum
  rw [mem_sphere,dist_zero_right]; nlinarith [norm_nonneg ((n:Space)+invV w)]

private noncomputable def denom (u a : Space) := 1+2*⟪u,a⟫+sq u*sq a
private noncomputable def bend (u a : Space) := (denom u a)⁻¹ • (u+sq u • a)
private theorem den_id {u : Space} (h : u≠0) (a : Space) :
    denom u a=sq u*sq (invV u+a) := by
  have e : sq (invV u+a)=sq (invV u)+2*⟪invV u,a⟫+sq a := by
    simp only [sq,inner_add_left,inner_add_right,real_inner_comm a (invV u)]; ring
  rw [e,inv_sq h,invV,real_inner_smul_left]
  unfold denom
  field_simp [sq_ne h] <;> ring
private theorem bend_eq {u a : Space} (h : u≠0) (_nw : invV u+a≠0) :
    bend u a=invV (invV u+a) := by
  change (denom u a)⁻¹ • _=(sq (invV u+a))⁻¹ • _
  rw [den_id h,mul_inv_rev,←smul_smul]
  congr 1
  rw [smul_add,smul_smul,inv_mul_cancel₀ (sq_ne h),one_smul]; rfl
private theorem den_ne (n x : UnitDir) {a : Space} (orth : ⟪a,(n:Space)⟫=0) :
    denom ((x:Space)-n) a≠0 := by
  by_cases eq : (x:Space)=(n:Space)
  · simp [eq,denom,sq]
  · rw [den_id (sub_ne_zero.mpr eq)]
    apply mul_ne_zero (sq_ne (sub_ne_zero.mpr eq)); apply sq_ne
    intro z
    have e := congrArg (fun v : Space => ⟪v,(n:Space)⟫) z
    simp only [inner_add_left,orth,add_zero,inv_height n x eq,inner_zero_left] at e
    norm_num at e

private noncomputable def shiftDir (n : UnitDir) (a : Space) (h : ⟪a,(n:Space)⟫=0) (x : UnitDir) : UnitDir :=
  ⟨(n:Space)+bend ((x:Space)-n) a, by
    by_cases eq : (x:Space)=(n:Space)
    · simpa [eq,bend,denom,sq] using! n.property
    · have level : ⟪invV ((x:Space)-n)+a,(n:Space)⟫= -(1/2:ℝ) := by rw [inner_add_left,h,add_zero,inv_height n x eq]
      have nw : invV ((x:Space)-n)+a≠0 := by intro z; rw [z,inner_zero_left] at level; norm_num at level
      rw [bend_eq (sub_ne_zero.mpr eq) nw]; exact tangent_inv n level⟩

private theorem shift_base (n : UnitDir) (a : Space) (h) : shiftDir n a h n=n := by
  apply Subtype.ext; simp [shiftDir,bend,denom,sq]
private theorem shift_zero (n x : UnitDir) : shiftDir n 0 (by simp) x=x := by
  apply Subtype.ext; simp [shiftDir,bend,denom,sq]
private theorem inv_shift (n x : UnitDir) {a : Space} (h : ⟪a,(n:Space)⟫=0) (ne : (x:Space)≠n) :
    ((shiftDir n a h x : UnitDir):Space)≠n ∧
    invV (((shiftDir n a h x : UnitDir):Space)-n)=invV ((x:Space)-n)+a := by
  have nw : invV ((x:Space)-n)+a≠0 := by
    intro z
    have e := congrArg (fun v : Space => ⟪v,(n:Space)⟫) z
    simp only [inner_add_left,h,add_zero,inv_height n x ne,inner_zero_left] at e
    norm_num at e
  have eq : ((shiftDir n a h x : UnitDir):Space)-n=invV (invV ((x:Space)-n)+a) := by
    change (n:Space)+bend _ _-n=_
    rw [add_sub_cancel_left,bend_eq (sub_ne_zero.mpr ne) nw]
  refine ⟨sub_ne_zero.mp (eq ▸ smul_ne_zero (inv_ne_zero (sq_ne nw)) nw),?_⟩
  rw [eq,invert_twice nw]

private theorem shift_back (n x : UnitDir) {a : Space} (h : ⟪a,(n:Space)⟫=0) :
    shiftDir n (-a) (by simp [h]) (shiftDir n a h x)=x := by
  by_cases ne : (x:Space)=(n:Space)
  · have e : x=n := Subtype.ext ne
    subst x; rw [shift_base,shift_base]
  · obtain ⟨nz,eq⟩ := inv_shift n x h ne
    obtain ⟨nz',eq'⟩ := inv_shift n (shiftDir n a h x) (a := -a) (by simp [h]) nz
    rw [eq,add_neg_cancel_right] at eq'
    apply Subtype.ext
    exact sub_left_inj.mp (by simpa only [invert_twice (sub_ne_zero.mpr nz'),invert_twice (sub_ne_zero.mpr ne)] using! congrArg invV eq')

private theorem shift_cont {B : Type*} [TopologicalSpace B] (n : B → UnitDir) (a : B → Space)
    (x : B → UnitDir) (cn : Continuous n) (h : ∀ b, ⟪a b,(n b:Space)⟫=0) (ca : Continuous a) (cx : Continuous x) :
    Continuous (fun b => shiftDir (n b) (a b) (h b) (x b)) := by
  apply Continuous.subtype_mk
  have cu : Continuous (fun b => ((x b:UnitDir):Space)-n b) := (continuous_subtype_val.comp cx).sub (continuous_subtype_val.comp cn)
  have cs : Continuous (fun b => sq (((x b:UnitDir):Space)-n b)) := cu.inner cu
  have caa : Continuous (fun b => sq (a b)) := ca.inner ca
  have den : Continuous (fun b => denom (((x b:UnitDir):Space)-n b) (a b)) :=
    (continuous_const.add (continuous_const.mul (cu.inner ca))).add (cs.mul caa)
  exact (continuous_subtype_val.comp cn).add ((den.inv₀ (fun b => den_ne (n b) (x b) (h b))).smul (cu.add (cs.smul ca)))

abbrev Radius := Ioi (0:ℝ)
private noncomputable def unit (x : Space) (h : x≠0) : UnitDir :=
  ⟨‖x‖⁻¹ • x,by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

private noncomputable def move (n : Radius → UnitDir) (a : Radius → Space) (h : ∀ r, ⟪a r,(n r:Space)⟫=0) (x : Space) : Space :=
  if hx : x=0 then 0 else
    let r : Radius := ⟨‖x‖,norm_pos_iff.mpr hx⟩
    ‖x‖ • ((shiftDir (n r) (a r) (h r) (unit x hx)):Space)

private theorem move_norm (n : Radius → UnitDir) (a) (h) (x : Space) : ‖move n a h x‖=‖x‖ := by
  by_cases hx : x=0
  · simp [move,hx]
  · simp [move,hx,norm_smul,norm_eq_of_mem_sphere]

private theorem move_ray (n : Radius → UnitDir) (a) (h) (r : Radius) (x : UnitDir) :
    move n a h ((r:ℝ) • (x:Space))=(r:ℝ) • ((shiftDir (n r) (a r) (h r) x):Space) := by
  have en : ‖(r:ℝ) • (x:Space)‖=(r:ℝ) := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property,norm_eq_of_mem_sphere,mul_one]
  have nz : (r:ℝ) • (x:Space)≠0 := norm_pos_iff.mp (en.symm ▸ r.property)
  rw [move,dif_neg nz]
  have eu : unit ((r:ℝ) • (x:Space)) nz=x := by
    apply Subtype.ext; change ‖(r:ℝ) • (x:Space)‖⁻¹ • (r:ℝ) • (x:Space)=_
    rw [en,smul_smul,inv_mul_cancel₀ r.property.ne',one_smul]
  have er : (⟨‖(r:ℝ) • (x:Space)‖,norm_pos_iff.mpr nz⟩ : Radius)=r := Subtype.ext en
  simp only [eu,er,en]

private theorem move_cont (n : Radius → UnitDir) (a : Radius → Space) (cn : Continuous n) (ca : Continuous a) (h) :
    Continuous (move n a h) := by
  have c : ContinuousOn (move n a h) {x : Space | x≠0} := by
    apply continuousOn_iff_continuous_restrict.mpr
    let rad (x : {x : Space // x≠0}) : Radius := ⟨‖(x:Space)‖,norm_pos_iff.mpr x.property⟩
    have cr : Continuous rad := continuous_subtype_val.norm.subtype_mk _
    have cu : Continuous (fun x : {x : Space // x≠0} => unit x.val x.property) := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul continuous_subtype_val
    have cs := shift_cont (n ∘ rad) (a ∘ rad) _ (cn.comp cr) (fun x => h (rad x)) (ca.comp cr) cu
    apply (continuous_subtype_val.norm.smul (continuous_subtype_val.comp cs)).congr
    intro x; symm; exact dif_neg x.property
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    change Tendsto _ _ (𝓝 (move n a h 0))
    rw [show move n a h 0=0 by simp [move]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [move_norm] using! (continuous_norm.tendsto' (0:Space) 0 (norm_zero))
  · exact (c x hx).continuousAt ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hx)

private noncomputable def radialHomeo (n : Radius → UnitDir) (a : Radius → Space) (cn : Continuous n) (ca : Continuous a) (h : ∀ r, ⟪a r,(n r:Space)⟫=0) : Space ≃ₜ Space where
  toFun := move n a h
  invFun := move n (fun r => -a r) (fun r => by simp [h])
  continuous_toFun := move_cont n a cn ca h
  continuous_invFun := move_cont n _ cn ca.neg _
  left_inv := by
    intro x; by_cases hx : x=0
    · simp [hx,move]
    let r : Radius := ⟨‖x‖,norm_pos_iff.mpr hx⟩
    have e : (r:ℝ) • ((unit x hx):Space)=x := by
      change ‖x‖ • ‖x‖⁻¹ • x=x; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    conv_lhs => arg 4; rw [←e]
    rw [move_ray,move_ray,shift_back,e]
  right_inv := by
    intro x; by_cases hx : x=0
    · simp [hx,move]
    let r : Radius := ⟨‖x‖,norm_pos_iff.mpr hx⟩
    have e : (r:ℝ) • ((unit x hx):Space)=x := by
      change ‖x‖ • ‖x‖⁻¹ • x=x; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    conv_lhs => arg 4; rw [←e]
    rw [move_ray,move_ray]
    have back := shift_back (n r) (unit x hx) (a := -a r) (by simp [h])
    simpa only [neg_neg,e] using! congrArg (fun u : UnitDir => (r:ℝ) • (u:Space)) back

theorem transport_radial_corner_moving_pole (n f g : Radius → UnitDir)
    (cn : Continuous n)
    (cf : Continuous f) (cg : Continuous g) (hf : ∀ r, (f r:Space)≠n r)
    (hg : ∀ r, (g r:Space)≠n r) :
    ∃ H : Space ≃ₜ Space, H 0=0 ∧ (∀ x, ‖H x‖=‖x‖) ∧
      (∀ r : Radius, H ((r:ℝ) • (n r:Space))=(r:ℝ) • (n r:Space)) ∧
      (∀ r : Radius, H ((r:ℝ) • (f r:Space))=(r:ℝ) • (g r:Space)) ∧
      ∀ (r : Radius), f r=g r → ∀ x : UnitDir, H ((r:ℝ) • (x:Space))=(r:ℝ) • (x:Space) := by
  let a (r : Radius) := invV ((g r:Space)-n r)-invV ((f r:Space)-n r)
  have cont (u : Radius → UnitDir) (cu : Continuous u) (hu : ∀ r, (u r:Space)≠n r) :
      Continuous (fun r => invV ((u r:Space)-n r)) := by
    have c := (continuous_subtype_val.comp cu).sub (continuous_subtype_val.comp cn)
    exact ((c.inner c).inv₀ (fun r => sq_ne (sub_ne_zero.mpr (hu r)))).smul c
  have ca : Continuous a := (cont _ cg hg).sub (cont _ cf hf)
  have orth (r) : ⟪a r,(n r:Space)⟫=0 := by dsimp only [a]; rw [inner_sub_left,inv_height (n r) _ (hg _),inv_height (n r) _ (hf _),sub_self]
  refine ⟨radialHomeo n a cn ca orth,by change move _ _ _ _=_; simp [move],move_norm n a orth,?_,?_,?_⟩
  · intro r; change move _ _ _ _=_; rw [move_ray,shift_base]
  · intro r; change move _ _ _ _=_; rw [move_ray]; congr 1
    obtain ⟨nz,eq⟩ := inv_shift (n r) (f r) (orth r) (hf r)
    have eq' : invV (((shiftDir (n r) (a r) (orth r) (f r)):Space)-n r)= invV ((g r:Space)-n r) := by rw [eq]; dsimp [a]; abel
    exact sub_left_inj.mp (by simpa only [invert_twice (sub_ne_zero.mpr nz),invert_twice (sub_ne_zero.mpr (hg r))] using! congrArg invV eq')
  · intro r eq x; change move _ _ _ _=_; rw [move_ray]
    have z : a r=0 := by simp [a,eq]
    simp only [z,shift_zero]

theorem transport_radial_corner (n : UnitDir) (f g : Radius → UnitDir)
    (cf : Continuous f) (cg : Continuous g) (hf : ∀ r, (f r:Space)≠n)
    (hg : ∀ r, (g r:Space)≠n) :
    ∃ H : Space ≃ₜ Space, H 0=0 ∧ (∀ x, ‖H x‖=‖x‖) ∧
      (∀ r : Radius, H ((r:ℝ) • (n:Space))=(r:ℝ) • (n:Space)) ∧
      (∀ r : Radius, H ((r:ℝ) • (f r:Space))=(r:ℝ) • (g r:Space)) ∧
      ∀ (r : Radius), f r=g r → ∀ x : UnitDir, H ((r:ℝ) • (x:Space))=(r:ℝ) • (x:Space) :=
  transport_radial_corner_moving_pole (fun _ => n) f g continuous_const cf cg hf hg

theorem uniform_radial_order (K : AnalyticKnot) (c : ℝ) :
    ∃ L R : ℝ, L<c ∧ c<R ∧ ∀ a∈Icc L R,
      StrictMonoOn (fun s => ‖K.curve s-K.curve a‖) (Icc a R) ∧
      StrictAntiOn (fun s => ‖K.curve s-K.curve a‖) (Icc L a) := by
  let v := deriv K.curve
  have cK := (K.analytic.contDiff (n:=1)).continuous
  have cv : Continuous v := (K.analytic.contDiff (n:=1)).continuous_deriv (by norm_num)
  have pos : 0<⟪v c,v c⟫ := real_inner_self_pos.mpr (K.regular c)
  have cont : Continuous (fun p : ℝ × ℝ => ⟪v p.1,v p.2⟫) := (cv.comp continuous_fst).inner (cv.comp continuous_snd)
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp ((cont.continuousAt (x:=(c,c))).preimage_mem_nhds ((isOpen_Ioi (a := (0:ℝ))).mem_nhds pos))
  let L := c-δ/2
  let R := c+δ/2
  have within (s) (hs : s∈Icc L R) : dist s c<δ := by
    rw [Real.dist_eq,abs_lt]; dsimp [L,R] at hs; constructor <;> linarith [hs.1,hs.2]
  have pair (s t) (hs : s∈Icc L R) (ht : t∈Icc L R) : 0<⟪v s,v t⟫ :=
    inside (a := (s,t)) (show (s,t)∈ball (c,c) δ from (max_lt (within s hs) (within t ht)))
  have mono (t) (ht : t∈Icc L R) : StrictMonoOn (fun x => ⟪K.curve x,v t⟫) (Icc L R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (cK.inner continuous_const).continuousOn
    intro s hs
    have de := ((K.analytic s trivial).differentiableAt.hasDerivAt.inner ℝ (hasDerivAt_const s (v t))).deriv
    rw [de]; simpa [v] using! pair s t (interior_subset hs) ht
  refine ⟨L,R,by dsimp [L]; linarith,by dsimp [R]; linarith,?_⟩
  intro a ha
  let g (s : ℝ) := ‖K.curve s-K.curve a‖^2
  have dg (s) : deriv g s=2*⟪K.curve s-K.curve a,v s⟫ :=
    (((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const _).norm_sq).deriv
  have cg : Continuous g := ((cK.sub continuous_const).norm.pow 2)
  constructor
  · have sqmono : StrictMonoOn g (Icc a R) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) cg.continuousOn
      intro s hs; rw [interior_Icc] at hs
      have mem : s∈Icc L R := ⟨ha.1.trans hs.1.le,hs.2.le⟩
      rw [dg,inner_sub_left]; exact mul_pos two_pos (sub_pos.mpr (mono s mem ha mem hs.1))
    intro s hs t ht lt
    have h := sqmono hs ht lt; dsimp [g] at h
    nlinarith only [h,norm_nonneg (K.curve s-K.curve a),norm_nonneg (K.curve t-K.curve a)]
  · have sqanti : StrictAntiOn g (Icc L a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) cg.continuousOn
      intro s hs; rw [interior_Icc] at hs
      have mem : s∈Icc L R := ⟨hs.1.le,hs.2.le.trans ha.2⟩
      rw [dg,inner_sub_left]; exact mul_neg_of_pos_of_neg two_pos (sub_neg.mpr (mono s mem mem ha hs.2))
    intro s hs t ht lt
    have h := sqanti hs ht lt; dsimp [g] at h
    nlinarith only [h,norm_nonneg (K.curve s-K.curve a),norm_nonneg (K.curve t-K.curve a)]

theorem straighten_source_arc_preserving_rays (f : ℝ → Space) {a b : ℝ} (ab : a<b)
    (cf : Continuous f) (start : f a=0)
    (order : StrictMonoOn (fun t => ‖f t‖) (Icc a b)) (Y : Set UnitDir)
    (avoid : ∀ n∈Y, ∀ t∈Ioc a b, ∀ r : ℝ, 0<r → f t≠r • (n:Space))
    (angular : ∀ (d : Radius → UnitDir) (B : Radius), Continuous d →
      (∀ n∈Y, ∀ r, (d r:Space)≠n) → ∃ H : Space ≃ₜ Space, H 0=0 ∧
        (∀ n∈Y, ∀ r : Radius, H (r.val • (n:Space))=r.val • (n:Space)) ∧
        (∀ r : Radius, H (r.val • (d r:Space))=r.val • (d B:Space)) ∧
        ∀ r : Radius, d r=d B → ∀ x : UnitDir, H (r.val • (x:Space))=r.val • (x:Space)) :
    ∃ H : Space ≃ₜ Space, (∀ x, ‖f b‖≤‖x‖ → H x=x) ∧
      (∀ n∈Y, ∀ r : ℝ, 0≤r → H (r • (n:Space))=r • (n:Space)) ∧
      H '' (f '' Icc a b) = edge 0 (f b) '' Icc (0:ℝ) 1 := by
  let R := ‖f b‖
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have Rp : 0<R := by simpa [start,R] using! order ha hb ab
  let rad (s : Icc a b) : Icc (0:ℝ) R := ⟨‖f s‖,norm_nonneg _,order.monotoneOn s.property hb s.property.2⟩
  have sur : Function.Surjective rad := by
    intro r
    obtain ⟨t,ht,et⟩ := intermediate_value_Icc ab.le cf.norm.continuousOn (show (r:ℝ)∈Icc ‖f a‖ ‖f b‖ from by simpa [start,R] using! r.property)
    exact ⟨⟨t,ht⟩,Subtype.ext et⟩
  let e := Equiv.ofBijective rad ⟨fun s t eq => Subtype.ext (order.injOn s.property t.property (congrArg Subtype.val eq)),sur⟩
  have ce : Continuous e := ((cf.comp continuous_subtype_val).norm).subtype_mk _
  let E := ce.homeoOfEquivCompactToT2
  let clip (r : Radius) : Icc (0:ℝ) R := ⟨min r.val R,le_min r.property.le Rp.le,min_le_right ..⟩
  let time (r : Radius) := E.symm (clip r)
  have ctime : Continuous time := E.symm.continuous.comp ((continuous_subtype_val.min continuous_const).subtype_mk _)
  have norm_time (r) : ‖f (time r)‖=min r.val R := congrArg Subtype.val (E.apply_symm_apply (clip r))
  have nz (r) : f (time r)≠0 := norm_pos_iff.mp ((norm_time r).symm ▸ lt_min r.property Rp)
  let d (r : Radius) := unit (f (time r)) (nz r)
  have cd : Continuous d := by
    have c := cf.comp (continuous_subtype_val.comp ctime)
    exact ((c.norm.inv₀ (fun r => norm_ne_zero_iff.mpr (nz r))).smul c).subtype_mk _
  have off (n) (hn : n∈Y) (r) : (d r:Space)≠n := by
    intro same
    have later : a<(time r).val := lt_of_le_of_ne (time r).property.1 (fun eq => nz r (eq ▸ start))
    apply avoid n hn _ ⟨later,(time r).property.2⟩ ‖f (time r)‖ (norm_pos_iff.mpr (nz _))
    rw [←same]; change _=‖f (time r)‖ • ‖f (time r)‖⁻¹ • _
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz _)),one_smul]
  let B : Radius := ⟨R,Rp⟩
  have time_of {t : ℝ} (ht : t∈Ioc a b) :
      let rt : Radius := ⟨‖f t‖,by simpa [start] using! order ha ⟨ht.1.le,ht.2⟩ ht.1⟩
      (time rt).val=t := by
    dsimp only
    have h : ‖f t‖ ≤ R := order.monotoneOn ⟨ht.1.le,ht.2⟩ hb ht.2
    let z : Icc a b := ⟨t,ht.1.le,ht.2⟩
    change _=z.val
    apply congrArg Subtype.val (show _=z from E.injective ?_)
    change E (E.symm _) = E z
    rw [E.apply_symm_apply]; exact Subtype.ext (min_eq_left h)
  have atB : (time B).val=b := time_of ⟨ab,le_rfl⟩
  obtain ⟨H,hzero,ray,graph,fixed⟩ := angular d B cd off
  have back (r : Radius) : ‖f (time r)‖ • ((d r):Space)=f (time r) := by
    change ‖_‖ • ‖f (time r)‖⁻¹ • f (time r)=_; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz r)),one_smul]
  have endpoint : (d B:Space)=R⁻¹ • f b := by change ‖f (time B)‖⁻¹ • f (time B)=_; rw [atB]
  refine ⟨H,?_,?_,?_⟩
  · intro x outside
    have pos := Rp.trans_le outside
    let q : Radius := ⟨‖x‖,pos⟩
    have ct : time q=time B := congrArg E.symm (Subtype.ext (show min ‖x‖ R=min R R by rw [min_eq_right outside,min_self]))
    have eq : d q=d B := Subtype.ext (by change ‖f (time q)‖⁻¹ • f (time q)=_; rw [ct]; rfl)
    have h := fixed q eq (unit x (norm_pos_iff.mp pos))
    simpa [unit,smul_smul,mul_inv_cancel₀ pos.ne',q] using! h
  · intro n hn r hr
    rcases hr.eq_or_lt with z|h
    · simp [←z,hzero]
    · exact ray n hn ⟨r,h⟩
  · have image_at {t} (ht : t∈Icc a b) : H (f t)=(‖f t‖/R) • f b := by
      rcases ht.1.eq_or_lt with z|h
      · simp [←z,start,hzero]
      have pos : 0<‖f t‖ := by simpa [start] using! order ha ht h
      let q : Radius := ⟨‖f t‖,pos⟩
      have atT : (time q).val=t := time_of ⟨h,ht.2⟩
      have input := back q
      rw [atT] at input
      calc
        H (f t) = H ((q:ℝ) • (d q:Space)) := congrArg H input.symm
        _ = (q:ℝ) • (d B:Space) := graph q
        _ = _ := by rw [endpoint,smul_smul,div_eq_mul_inv]
    ext x; constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      refine ⟨‖f t‖/R,⟨div_nonneg (norm_nonneg _) Rp.le,(div_le_one Rp).mpr (order.monotoneOn ht hb ht.2)⟩,?_⟩
      simp [edge,image_at ht]
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨t,ht,e⟩ := intermediate_value_Icc ab.le cf.norm.continuousOn
        (show u*R∈Icc ‖f a‖ ‖f b‖ from ⟨by rw [start,norm_zero]; exact mul_nonneg hu.1 Rp.le,mul_le_of_le_one_left Rp.le hu.2⟩)
      change ‖f t‖=u*R at e
      exact ⟨f t,⟨t,ht,rfl⟩,by rw [image_at ht,e,mul_div_cancel_right₀ _ Rp.ne']; simp [edge]⟩

theorem straighten_source_arc (f : ℝ → Space) {a b : ℝ} (ab : a<b)
    (cf : Continuous f) (start : f a=0)
    (order : StrictMonoOn (fun t => ‖f t‖) (Icc a b)) (n : UnitDir)
    (avoid : ∀ t∈Ioc a b, ∀ r : ℝ, 0<r → f t≠r • (n:Space)) :
    ∃ H : Space ≃ₜ Space, (∀ x, ‖f b‖≤‖x‖ → H x=x) ∧
      (∀ r : ℝ, 0≤r → H (r • (n:Space))=r • (n:Space)) ∧
      H '' (f '' Icc a b) = edge 0 (f b) '' Icc (0:ℝ) 1 := by
  obtain ⟨H,far,keep,img⟩ := straighten_source_arc_preserving_rays f ab cf start order {n}
    (fun u hu => (mem_singleton_iff.mp hu) ▸ avoid) (by
      intro d B cd hd
      have off := hd n (mem_singleton n)
      obtain ⟨J,j0,_,ray,move,still⟩ := transport_radial_corner n d (fun _ => d B)
        cd continuous_const off (fun _ => off B)
      exact ⟨J,j0,fun u hu => (mem_singleton_iff.mp hu) ▸ ray,move,still⟩)
  exact ⟨H,far,keep n (mem_singleton n),img⟩

open Trefoil.OneHole Trefoil.OneHole.Extraction

theorem choose_frames (K : AnalyticKnot) (np : ¬LiesInPlane K) (A B : Space) (ne : A≠B)
    {a₁ a₂ b₁ b₂ : ℝ} (aa : a₁<a₂) (bb : b₁<b₂) :
    ∃ s∈Ioo a₁ a₂, ∃ f∈Ioo b₁ b₂,
      LinearIndependent ℝ ![A-B,K.curve s-B,K.curve f-B] := by
  classical
  have addpoint {n : ℕ} (old : Fin n → Space) (ind : LinearIndependent ℝ old)
      (small : n<3) {x y : ℝ} (xy : x<y) :
      ∃ z∈Ioo x y, K.curve z-B ∉ Submodule.span ℝ (range old) := by
    let W := Submodule.span ℝ (range old)
    have proper : W<⊤ := lt_top_iff_ne_top.mpr (by
      intro full
      have dim := finrank_span_eq_card ind
      change Module.finrank ℝ W=_ at dim
      rw [full,finrank_top,finrank_euclideanSpace_fin] at dim
      simp at dim; omega)
    obtain ⟨φ,nz,vanish⟩ := W.exists_dual_map_eq_bot_of_lt_top proper inferInstance
    let N := LinearMap.toContinuousLinearMap φ
    have nn : N≠0 := fun h => nz (LinearMap.ext fun x => congrArg (fun q : Space →L[ℝ] ℝ => q x) h)
    have finite := finite_plane_hits K np N nn (N B) x y
    by_contra! miss
    apply Ioo_infinite xy (finite.subset (fun z hz => ?_))
    refine ⟨Ioo_subset_Icc_self hz,sub_eq_zero.mp ?_⟩
    rw [←map_sub]
    have m : N (K.curve z-B)∈W.map φ := ⟨_,miss z hz,rfl⟩
    simpa only [vanish,Submodule.mem_bot] using! m
  have one : LinearIndependent ℝ (![A-B] : Fin 1 → Space) :=
    (linearIndependent_unique_iff).mpr (sub_ne_zero.mpr ne)
  obtain ⟨s,hs,off⟩ := addpoint _ one (by decide) aa
  have two : LinearIndependent ℝ (![A-B,K.curve s-B] : Fin 2 → Space) := by
    have li := (linearIndependent_finSnoc.mpr ⟨one,off⟩)
    convert! li using 1; funext i; fin_cases i <;> rfl
  obtain ⟨f,hf,last⟩ := addpoint _ two (by decide) bb
  refine ⟨s,hs,f,hf,?_⟩
  have li := (linearIndependent_finSnoc.mpr ⟨two,last⟩)
  convert! li using 1; funext i; fin_cases i <;> rfl

theorem trim_from_radius_of_clear_initial_arc (K : AnalyticKnot) {a s b : ℝ} (as' : a<s) (sb : s<b)
    (simple : Disjoint (edge (K.curve b) (K.curve a) '' Ioo 0 1) (K.curve '' Ioc a s))
    (order : StrictMonoOn (fun t => ‖K.curve t-K.curve a‖) (Icc a s))
    (small : ‖K.curve s-K.curve a‖ < ‖K.curve b-K.curve a‖)
    (far : ∀ t∈Icc s b, ‖K.curve s-K.curve a‖ ≤ ‖K.curve t-K.curve a‖) :
    ∃ J : Space ≃ₜ Space,
      (∀ x, ‖K.curve s-K.curve a‖≤‖x-K.curve a‖ → J x=x) ∧
      (∀ t∈Icc s b,J (K.curve t)=K.curve t) ∧
      (∀ t∈Icc (0:ℝ) 1,J (edge (K.curve b) (K.curve a) t)=edge (K.curve b) (K.curve a) t) ∧
      J '' (K.curve '' Icc a s)=edge (K.curve a) (K.curve s) '' Icc 0 1 := by
  let A := K.curve a
  let f (t : ℝ) := K.curve t-A
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have cont : Continuous f := cf.sub continuous_const
  have zero : f a=0 := sub_self _
  have bpos : 0<‖f b‖ := (norm_nonneg _).trans_lt small
  let n := unit (f b) (norm_pos_iff.mp bpos)
  have ray (r : ℝ) : r • (n:Space)=(r/‖f b‖) • f b := by
    change r • ‖f b‖⁻¹ • f b=_; rw [smul_smul,div_eq_mul_inv]
  have from_end (u : ℝ) : edge (K.curve b) A u = ((1-u) • f b)+A := by
    simp only [edge,f,smul_sub]; module
  have avoid (t) (ht : t∈Ioc a s) (r : ℝ) (rp : 0<r) (hit : f t=r • (n:Space)) : False := by
    have nr : ‖f t‖=r := by rw [hit,norm_smul,norm_eq_of_mem_sphere n,Real.norm_of_nonneg rp.le,mul_one]
    have smallr : r<‖f b‖ := nr ▸ (order.monotoneOn ⟨ht.1.le,ht.2⟩ ⟨as'.le,le_rfl⟩ ht.2).trans_lt small
    have q := div_lt_one (a:=r) (b:=‖f b‖) bpos
    have u : 1-r/‖f b‖∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr (q.mpr smallr),sub_lt_self _ (div_pos rp bpos)⟩
    apply Set.disjoint_left.mp simple _ ⟨t,ht,rfl⟩
    refine ⟨1-r/‖f b‖,u,?_⟩
    rw [from_end,sub_sub_cancel,←ray,←hit]; exact sub_add_cancel _ _
  obtain ⟨H,exterior,pole,imageH⟩ := straighten_source_arc f as' cont zero order n avoid
  let J := ((Homeomorph.subRight A).trans H).trans (Homeomorph.addRight A)
  have eval (x) : J x=H (x-A)+A := rfl
  have extfix (x : Space) (hx : ‖f s‖≤‖x-A‖) : J x=x := by rw [eval,exterior _ hx,sub_add_cancel]
  have edgefix (t) (ht : t∈Icc (0:ℝ) 1) : J (edge (K.curve b) A t)=edge (K.curve b) A t := by
    have r := pole ((1-t)*‖f b‖) (mul_nonneg (sub_nonneg.mpr ht.2) bpos.le)
    rw [ray,mul_div_cancel_right₀ _ bpos.ne'] at r
    rw [eval,from_end,add_sub_cancel_right,r]
  refine ⟨J,extfix,fun t ht => extfix _ (far t ht),edgefix,?_⟩
  have edge_eq (u : ℝ) : edge A (K.curve s) u=edge 0 (f s) u+A := by
    simp only [edge,f,smul_zero,zero_add,smul_sub]; module
  have shortimg : J '' (K.curve '' Icc a s)=edge A (K.curve s) '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      obtain ⟨u,hu,eq⟩ := imageH ▸ (show H (f t)∈H '' (f '' Icc a s) from ⟨_,⟨t,ht,rfl⟩,rfl⟩)
      exact ⟨u,hu,(edge_eq u).trans (congrArg (·+A) eq)⟩
    · rintro ⟨u,hu,rfl⟩
      have hit : edge 0 (f s) u∈ H '' (f '' Icc a s) := imageH.symm ▸ mem_image_of_mem _ hu
      obtain ⟨_,⟨t,ht,rfl⟩,eq⟩ := hit
      exact ⟨_,⟨t,ht,rfl⟩,(congrArg (·+A) eq).trans (edge_eq u).symm⟩
  exact shortimg

theorem trim_from_radius (K : AnalyticKnot) {a s b : ℝ} (as' : a<s) (sb : s<b)
    (simple : simpleClosure K a b)
    (order : StrictMonoOn (fun t => ‖K.curve t-K.curve a‖) (Icc a s))
    (small : ‖K.curve s-K.curve a‖ < ‖K.curve b-K.curve a‖)
    (far : ∀ t∈Icc s b, ‖K.curve s-K.curve a‖ ≤ ‖K.curve t-K.curve a‖) :
    ∃ J : Space ≃ₜ Space,
      (∀ x, ‖K.curve s-K.curve a‖≤‖x-K.curve a‖ → J x=x) ∧
      (∀ t∈Icc s b,J (K.curve t)=K.curve t) ∧
      (∀ t∈Icc (0:ℝ) 1,J (edge (K.curve b) (K.curve a) t)=edge (K.curve b) (K.curve a) t) ∧
      J '' (K.curve '' Icc a s)=edge (K.curve a) (K.curve s) '' Icc 0 1 :=
  trim_from_radius_of_clear_initial_arc K as' sb
    (simple.mono_right (image_mono (show Ioc a s ⊆ Icc a b from fun _ h => ⟨h.1.le,h.2.trans sb.le⟩))) order small far

theorem trim_closed_arc_start (K : AnalyticKnot) {a b : ℝ} (ab : a<b)
    (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space}
    (closedT : IsClosed T) (apart : Disjoint (closedArc K a b) T) :
    ∃ bound>a, ∀ s∈Ioo a bound, s<b ∧ ∃ H : Space ≃ₜ Space,
      (∀ x∈T, H x=x) ∧ (∀ t∈Icc s b, H (K.curve t)=K.curve t) ∧
      (∀ t∈Icc (0:ℝ) 1, H (edge (K.curve b) (K.curve a) t)=edge (K.curve b) (K.curve a) t) ∧
      H '' (closedArc K a b) =
        (edge (K.curve a) (K.curve s) '' Icc 0 1 ∪ K.curve '' Icc s b) ∪
          edge (K.curve b) (K.curve a) '' Icc 0 1 := by
  let A := K.curve a
  let f (t : ℝ) := K.curve t-A
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have cont : Continuous f := cf.sub continuous_const
  have zero : f a=0 := sub_self _
  obtain ⟨L,R,hl,hr,rad⟩ := uniform_radial_order K a
  let m := min R b
  have am : a<m := lt_min hr ab
  have mb : m≤b := min_le_right ..
  have mr : m≤R := min_le_left ..
  have order := (rad a ⟨hl.le,hr.le⟩).1
  let remote := K.curve '' Icc m b ∪ T
  have closed : IsClosed remote := (isCompact_Icc.image cf).isClosed.union closedT
  have off : A∈remoteᶜ := by
    rintro (⟨t,ht,eq⟩|h)
    · exact curve_distinct_short K (am.trans_le ht.1) (ht.2.trans_lt span) eq
    · exact Set.disjoint_left.mp apart (show A∈closedArc K a b from Or.inl ⟨a,left_mem_Icc.mpr ab.le,rfl⟩) h
  obtain ⟨δ,dp,clear⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds off)
  have bpos : 0<‖f b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (curve_distinct_short K ab span))
  have small : f a∈ball 0 (min δ ‖f b‖) := by simpa [zero] using! lt_min dp bpos
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp ((cont.continuousAt (x:=a)).preimage_mem_nhds (isOpen_ball.mem_nhds small))
  refine ⟨min m (a+ε),lt_min am (by linarith),?_⟩
  intro s hs
  have sm := hs.2.trans_le (min_le_left ..)
  have sb := sm.trans_le mb
  have hε := hs.2.trans_le (min_le_right ..)
  have sz : ‖f s‖<min δ ‖f b‖ := by
    have h := near (show s∈ball a ε by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs.1)]; linarith)
    simpa [mem_ball] using! h
  have sr := sm.le.trans mr
  have radius_far (x) (hx : x∈remote) : ‖f s‖≤‖x-A‖ := by
    have d : δ≤‖x-A‖ := le_of_not_gt (fun lt => (clear (show x∈ball A δ by rwa [mem_ball,dist_eq_norm])) hx)
    exact (sz.trans_le (min_le_left ..)).le.trans d
  have far (t) (ht : t∈Icc s b) : ‖f s‖≤‖f t‖ := by
    rcases le_total m t with h|h
    · exact radius_far _ (Or.inl ⟨t,⟨h,ht.2⟩,rfl⟩)
    · exact order.monotoneOn ⟨hs.1.le,sr⟩ ⟨hs.1.le.trans ht.1,h.trans mr⟩ ht.1
  obtain ⟨J,extfix,tailfix,edgefix,shortimg⟩ := trim_from_radius K hs.1 sb simple
    (order.mono (Icc_subset_Icc_right sr)) (sz.trans_le (min_le_right ..)) far
  refine ⟨sb,J,fun x hx => extfix _ (radius_far _ (Or.inr hx)),tailfix,edgefix,?_⟩
  have mapfix {X : Set Space} (hf : ∀ x∈X,J x=x) : J '' X=X := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; rwa [hf _ hy]
    · intro hx; exact ⟨x,hx,hf _ hx⟩
  have cut : Icc a b=Icc a s ∪ Icc s b := (Icc_union_Icc_eq_Icc hs.1.le sb.le).symm
  unfold closedArc shortcut
  rw [cut,image_union,image_union,image_union,shortimg,mapfix (X:=K.curve '' Icc s b)
      (by rintro _ ⟨t,ht,rfl⟩; exact tailfix _ ht),mapfix (X:=edge (K.curve b) A '' Icc 0 1)
      (by rintro _ ⟨t,ht,rfl⟩; exact edgefix _ ht)]

theorem nonsplit_trim_start (K : AnalyticKnot) {a b : ℝ} (ab : a<b)
    (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space} (ct : IsClosed T)
    (apart : Disjoint (closedArc K a b) T) (ns : ¬SphereSeparated (closedArc K a b) T) :
    ∃ bound>a, ∀ s∈Ioo a bound,
      ¬SphereSeparated ((edge (K.curve a) (K.curve s) '' Icc 0 1 ∪ K.curve '' Icc s b) ∪
        edge (K.curve b) (K.curve a) '' Icc 0 1) T := by
  obtain ⟨c,hc,h⟩ := trim_closed_arc_start K ab span simple ct apart
  refine ⟨c,hc,?_⟩
  intro s hs sep
  obtain ⟨_,H,hT,_,_,eq⟩ := h s hs
  obtain ⟨J,r,rp,first,last⟩ := sep
  exact ns ⟨H.trans J,r,rp,fun x hx => first (eq ▸ mem_image_of_mem H hx),
    fun x hx => last (show H x∈T from (hT x hx).symm ▸ hx)⟩

theorem uniform_trim_at_start_of_local_clearance (K : AnalyticKnot) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (hp : 0<η) :
    ∃ bound>a, ∀ s∈Ioo a bound, ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<s ∧ s<p.2 ∧ (∀ t∈Icc s p.2, dist (K.curve s) (K.curve p.1) ≤ dist (K.curve t) (K.curve p.1)) ∧ (Disjoint (edge (K.curve p.2) (K.curve p.1) '' Ioo 0 1) (K.curve '' Ioc p.1 s) →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve a) η, J x=x) ∧
          (∀ t∈Icc s p.2,J (K.curve t)=K.curve t) ∧
          (∀ t∈Icc (0:ℝ) 1,J (edge (K.curve p.2) (K.curve p.1) t)=edge (K.curve p.2) (K.curve p.1) t) ∧
          J '' (K.curve '' Icc p.1 s)=edge (K.curve p.1) (K.curve s) '' Icc 0 1) := by
  let A := K.curve a
  have cf := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨L,R,hl,hr,rad⟩ := uniform_radial_order K a
  let m := (a+min R b)/2
  have lesser := lt_min hr ab
  have am : a<m := by dsimp [m]; linarith
  have msmall : m<min R b := by dsimp [m]; linarith
  have mr := msmall.trans_le (min_le_left ..)
  have mb := msmall.trans_le (min_le_right ..)
  let M := (b+(a+1))/2
  have bM : b<M := by dsimp [M]; linarith
  have Mshort : M<a+1 := by dsimp [M]; linarith
  let remote := K.curve '' Icc m M
  have away : A∈remoteᶜ := by
    rintro ⟨t,ht,eq⟩; exact curve_distinct_short K (am.trans_le ht.1) (ht.2.trans_lt Mshort) eq
  obtain ⟨δ,dp,clear⟩ := Metric.mem_nhds_iff.mp ((isCompact_Icc.image cf).isClosed.isOpen_compl.mem_nhds away)
  let ρ := min δ η / 4
  have rp : 0<ρ := div_pos (lt_min dp hp) (by norm_num)
  have rδ : 4*ρ≤δ := by dsimp [ρ]; linarith [min_le_left δ η]
  have rη : 4*ρ≤η := by dsimp [ρ]; linarith [min_le_right δ η]
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp ((cf.continuousAt (x:=a)).preimage_mem_nhds (Metric.ball_mem_nhds A rp))
  refine ⟨min m (a+ε),lt_min am (by linarith),?_⟩
  intro s hs
  have sm := hs.2.trans_le (min_le_left ..)
  have se := hs.2.trans_le (min_le_right ..)
  have sρ : dist (K.curve s) A<ρ := near (show s∈ball a ε by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs.1)]; linarith)
  have ca : Continuous (fun p : ℝ × ℝ => K.curve p.1) := cf.comp continuous_fst
  have close := (ca.continuousAt (x:=(a,b))).preimage_mem_nhds (Metric.ball_mem_nhds A rp)
  have left := (continuous_fst.continuousAt (x:=(a,b))).preimage_mem_nhds (Ioo_mem_nhds hl hs.1)
  have right := (continuous_snd.continuousAt (x:=(a,b))).preimage_mem_nhds (Ioo_mem_nhds mb bM)
  filter_upwards [close,left,right] with p c l r
  change dist (K.curve p.1) A<ρ at c
  change p.1∈Ioo L s at l
  change p.2∈Ioo m M at r
  have sb := sm.trans r.1
  let O := K.curve p.1
  have distSO : dist (K.curve s) O<2*ρ := by
    have triangle := dist_triangle_right (K.curve s) O A
    linarith
  have far (t) (ht : t∈Icc m M) : 2*ρ<dist (K.curve t) O := by
    have out : δ≤dist (K.curve t) A := le_of_not_gt (fun h => (clear (show K.curve t∈ball A δ from h)) ⟨t,ht,rfl⟩)
    have triangle := dist_triangle (K.curve t) O A
    change dist O A<ρ at c
    linarith
  have ord := (rad p.1 ⟨l.1.le,(l.2.trans (sm.trans mr)).le⟩).1
  have size : ‖K.curve s-O‖<‖K.curve p.2-O‖ := by
    simpa only [dist_eq_norm] using! distSO.trans (far _ ⟨r.1.le,r.2.le⟩)
  have safe (t) (ht : t∈Icc s p.2) : ‖K.curve s-O‖ ≤ ‖K.curve t-O‖ := by
    rcases le_total m t with h|h
    · simpa only [dist_eq_norm] using! (distSO.trans (far _ ⟨h,ht.2.trans r.2.le⟩)).le
    · exact ord.monotoneOn ⟨l.2.le,(sm.trans mr).le⟩ ⟨l.2.le.trans ht.1,h.trans mr.le⟩ ht.1
  refine ⟨l.2,sb,fun t ht => by simpa only [dist_eq_norm] using! safe t ht,?_⟩
  intro simple
  obtain ⟨J,extfix,tailfix,edgefix,img⟩ := trim_from_radius_of_clear_initial_arc K l.2 sb simple
    (ord.mono (Icc_subset_Icc_right (sm.trans mr).le)) size safe
  refine ⟨J,?_,tailfix,edgefix,img⟩
  intro x hx
  have farx : η≤dist x A := le_of_not_gt hx
  have tri := dist_triangle x O A
  change dist O A<ρ at c
  apply extfix
  simpa only [dist_eq_norm] using! (show dist (K.curve s) O≤dist x O by linarith)

theorem uniform_trim_at_start (K : AnalyticKnot) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (hp : 0<η) :
    ∃ bound>a, ∀ s∈Ioo a bound, ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<s ∧ s<p.2 ∧ (∀ t∈Icc s p.2, dist (K.curve s) (K.curve p.1) ≤ dist (K.curve t) (K.curve p.1)) ∧ (simpleClosure K p.1 p.2 →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve a) η, J x=x) ∧
          (∀ t∈Icc s p.2,J (K.curve t)=K.curve t) ∧
          (∀ t∈Icc (0:ℝ) 1,J (edge (K.curve p.2) (K.curve p.1) t)=edge (K.curve p.2) (K.curve p.1) t) ∧
          J '' (K.curve '' Icc p.1 s)=edge (K.curve p.1) (K.curve s) '' Icc 0 1) := by
  obtain ⟨d,dp,trim⟩ := uniform_trim_at_start_of_local_clearance K ab span hp
  refine ⟨d,dp,fun s hs => (trim s hs).mono ?_⟩
  intro p ker
  exact ⟨ker.1,ker.2.1,ker.2.2.1,fun simple => ker.2.2.2
    (simple.mono_right (image_mono (show Ioc p.1 s ⊆ Icc p.1 p.2 from fun _ h => ⟨h.1.le,h.2.trans ker.2.1.le⟩)))⟩

noncomputable def reverseSource (K : AnalyticKnot) : AnalyticKnot where
  curve t := K.curve (-t)
  periodic t := by simpa [neg_add,sub_eq_add_neg,add_comm] using! K.periodic.sub_eq (-t)
  analytic := by
    intro t _; exact (K.analytic (-t) trivial).comp (analyticAt_id.neg)
  regular t := by
    have hd := (K.analytic (-t) trivial).differentiableAt.hasDerivAt.scomp t (hasDerivAt_neg t)
    change deriv (K.curve ∘ Neg.neg) t≠0
    rw [hd.deriv]; simpa using! K.regular (-t)
  embedded := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with lt|same|gt
    · exact ((curve_distinct_short K (neg_lt_neg lt) (by linarith [hx.1,hy.2])) eq).elim
    · exact same
    · exact ((curve_distinct_short K (neg_lt_neg gt) (by linarith [hy.1,hx.2])) eq.symm).elim

theorem revArc (K : AnalyticKnot) (a b : ℝ) :
    (reverseSource K).curve '' Icc (-b) (-a)=K.curve '' Icc a b := by
  ext x; constructor
  · rintro ⟨t,ht,rfl⟩; exact ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩; exact ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by simp [reverseSource]⟩

theorem revEdge (A B : Space) (u : ℝ) : edge A B (1-u)=edge B A u := by unfold edge; module

theorem revClosedSegment (A B : Space) :
    edge A B '' Icc 0 1=edge B A '' Icc 0 1 := by
  ext x
  constructor <;> rintro ⟨u,hu,rfl⟩ <;>
    exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,revEdge _ _ _⟩

theorem reverseSimple (K : AnalyticKnot) {a b : ℝ} (h : simpleClosure K a b) :
    simpleClosure (reverseSource K) (-b) (-a) := by
  unfold simpleClosure
  rw [revArc]
  apply Set.disjoint_left.mpr
  rintro x ⟨u,hu,rfl⟩ hx
  apply Set.disjoint_left.mp h _ hx
  exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,by simpa [reverseSource] using! revEdge (K.curve b) (K.curve a) u⟩

theorem uniform_trim_at_end (K : AnalyticKnot) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (hp : 0<η) :
    ∃ bound<b, ∀ f∈Ioo bound b, ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<f ∧ f<p.2 ∧ (∀ t∈Icc p.1 f, dist (K.curve f) (K.curve p.2) ≤ dist (K.curve t) (K.curve p.2)) ∧ (simpleClosure K p.1 p.2 →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve b) η, J x=x) ∧
          (∀ t∈Icc p.1 f,J (K.curve t)=K.curve t) ∧
          (∀ t∈Icc (0:ℝ) 1,J (edge (K.curve p.2) (K.curve p.1) t)=edge (K.curve p.2) (K.curve p.1) t) ∧
          J '' (K.curve '' Icc f p.2)=edge (K.curve f) (K.curve p.2) '' Icc 0 1) := by
  obtain ⟨u,bu,trim⟩ := uniform_trim_at_start (reverseSource K) (neg_lt_neg ab) (by linarith) hp
  refine ⟨-u,by linarith,?_⟩
  intro f hf
  have negf : -f ∈ Ioo (-b) u := ⟨by linarith [hf.2],by linarith [hf.1]⟩
  let rev (p : ℝ × ℝ) := (-p.2,-p.1)
  have cr : Continuous rev := continuous_snd.neg.prodMk continuous_fst.neg
  filter_upwards [(cr.continuousAt (x:=(a,b))) (trim _ negf)] with p good
  rcases good with ⟨lo,hi,safe,works⟩
  change -p.2 < -f at lo
  change -f < -p.1 at hi
  refine ⟨by linarith,by linarith,?_,?_⟩
  · intro t ht
    have h := safe (-t) ⟨by change -f ≤ -t; linarith [ht.2],by change -t ≤ -p.1; linarith [ht.1]⟩
    simpa [reverseSource,rev] using! h
  intro simple
  obtain ⟨J,outside,stay,closing,img⟩ := works (reverseSimple K simple)
  refine ⟨J,by simpa [reverseSource] using! outside,?_,?_,?_⟩
  · intro t ht
    have h := stay (-t) ⟨by change -f≤ -t; linarith [ht.2],by change -t≤ -p.1; linarith [ht.1]⟩
    simpa [reverseSource] using! h
  · intro t ht
    have h := closing (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa [reverseSource,rev,revEdge] using! h
  · change J '' ((reverseSource K).curve '' Icc (-p.2) (-f)) = edge ((reverseSource K).curve (-p.2)) ((reverseSource K).curve (-f)) '' Icc 0 1 at img
    rw [revArc] at img
    simpa only [reverseSource,neg_neg,revClosedSegment (K.curve p.2) (K.curve f)] using! img

noncomputable def trimmedLoop (K : AnalyticKnot) (a s f b : ℝ) : Set Space :=
  (edge (K.curve a) (K.curve s) '' Icc 0 1 ∪ K.curve '' Icc s f ∪
    edge (K.curve f) (K.curve b) '' Icc 0 1) ∪ edge (K.curve b) (K.curve a) '' Icc 0 1

theorem uniform_two_end_trim_fixing_chord (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (pos : 0<η) (balls : Disjoint (ball (K.curve a) η) (ball (K.curve b) η)) :
    ∃ s f, a<s ∧ s<f ∧ f<b ∧
      LinearIndependent ℝ ![K.curve a-K.curve b,K.curve s-K.curve b,K.curve f-K.curve b] ∧
      K.curve s∈ball (K.curve a) η ∧ K.curve f∈ball (K.curve b) η ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<s ∧ f<p.2 ∧
      (∀ t∈Icc s f, dist (K.curve s) (K.curve p.1)≤dist (K.curve t) (K.curve p.1)) ∧
      (∀ t∈Icc s f, dist (K.curve f) (K.curve p.2)≤dist (K.curve t) (K.curve p.2)) ∧
      (simpleClosure K p.1 p.2 →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve a) η ∪ ball (K.curve b) η, J x=x) ∧
          J '' closedArc K p.1 p.2=trimmedLoop K p.1 s f p.2 ∧
          ∀ u ∈ Icc (0:ℝ) 1, J (edge (K.curve p.2) (K.curve p.1) u)=edge (K.curve p.2) (K.curve p.1) u) := by
  obtain ⟨c,ac,start⟩ := uniform_trim_at_start K ab span pos
  obtain ⟨d,db,finish⟩ := uniform_trim_at_end K ab span pos
  let mid := (a+b)/2
  have am : a<mid := by dsimp [mid]; linarith
  have mb : mid<b := by dsimp [mid]; linarith
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have near := (cf.continuousAt (x:=a)).preimage_mem_nhds (Metric.ball_mem_nhds (K.curve a) pos)
  obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp near
  have nearB := (cf.continuousAt (x:=b)).preimage_mem_nhds (Metric.ball_mem_nhds (K.curve b) pos)
  obtain ⟨ε',ep',insideB⟩ := Metric.mem_nhds_iff.mp nearB
  obtain ⟨s,⟨as',su⟩,f,⟨fl,fb⟩,basis⟩ := choose_frames K np (K.curve a) (K.curve b)
    (curve_distinct_short K ab span).symm (lt_min (lt_min ac am) (show a<a+ε by linarith))
    (max_lt (max_lt db mb) (show b-ε'<b by linarith))
  have low := (max_lt_iff.mp fl).1
  have fNear : K.curve f∈ball (K.curve b) η := insideB (show f∈ball b ε' by
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr fb)]; linarith [(max_lt_iff.mp fl).2])
  have sc := (lt_min_iff.mp (lt_min_iff.mp su).1).1
  have sm := (lt_min_iff.mp (lt_min_iff.mp su).1).2
  have sNear : K.curve s∈ball (K.curve a) η := inside (show s∈ball a ε by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr as')]; linarith [(lt_min_iff.mp su).2])
  have df := (max_lt_iff.mp low).1
  have sf := sm.trans (max_lt_iff.mp low).2
  refine ⟨s,f,as',sf,fb,basis,sNear,fNear,?_⟩
  have firstNear := (continuous_fst.continuousAt (x:=(a,b))).preimage_mem_nhds near
  filter_upwards [start _ ⟨as',sc⟩,finish _ ⟨df,fb⟩,firstNear] with p left right close
  obtain ⟨ps,_,radA,left⟩ := left
  obtain ⟨_,fp,radB,right⟩ := right
  refine ⟨ps,fp,fun t ht => radA t ⟨ht.1,ht.2.trans fp.le⟩,fun t ht => radB t ⟨ps.le.trans ht.1,ht.2⟩,?_⟩
  intro simple
  obtain ⟨H,hext,htail,hclose,hs⟩ := left simple
  obtain ⟨J,jext,jtail,jclose,jf⟩ := right simple
  let chord (x y : ℝ) := edge (K.curve x) (K.curve y) '' Icc (0:ℝ) 1
  have imgFix (F : Space ≃ₜ Space) (U : Set Space) (h : ∀ x∈U,F x=x) : F '' U=U := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; rwa [h y hy]
    · intro hx; exact ⟨x,hx,h x hx⟩
  have keepchord : J '' chord p.1 s=chord p.1 s := imgFix _ _ (by
    rintro _ ⟨u,hu,rfl⟩
    apply jext
    apply Set.disjoint_left.mp balls
    exact (convex_ball (K.curve a) η) close sNear (sub_nonneg.mpr hu.2) hu.1 (by ring))
  have Htail : H '' (K.curve '' Icc s p.2)=K.curve '' Icc s p.2 := imgFix _ _ (by
    rintro _ ⟨t,ht,rfl⟩; exact htail _ ht)
  have core : J '' (K.curve '' Icc s f)=K.curve '' Icc s f := imgFix _ _ (by
    rintro _ ⟨t,ht,rfl⟩; exact jtail _ ⟨ps.le.trans ht.1,ht.2⟩)
  have HC : H '' chord p.2 p.1=chord p.2 p.1 := imgFix _ _ (by rintro _ ⟨t,ht,rfl⟩; exact hclose _ ht)
  have JC : J '' chord p.2 p.1=chord p.2 p.1 := imgFix _ _ (by rintro _ ⟨t,ht,rfl⟩; exact jclose _ ht)
  refine ⟨H.trans J,?_,?_,fun u hu => (congrArg J (hclose u hu)).trans (jclose u hu)⟩
  · intro x hx
    change J (H x)=x
    rw [hext _ (fun h => hx (Or.inl h)),jext _ (fun h => hx (Or.inr h))]
  · change (fun x => J (H x)) '' (K.curve '' Icc p.1 p.2 ∪ chord p.2 p.1)=_
    rw [←image_image (f:=H) (g:=J),←Icc_union_Icc_eq_Icc ps.le (sf.le.trans fp.le)]
    simp only [image_union,hs,Htail,HC,JC]
    change (J '' chord p.1 s ∪ J '' (K.curve '' Icc s p.2)) ∪ chord p.2 p.1=_
    rw [keepchord,←Icc_union_Icc_eq_Icc sf.le fp.le]
    simp only [image_union,core,jf]
    exact congrArg (· ∪ chord p.2 p.1) (union_assoc _ _ _).symm

theorem uniform_two_end_trim (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (pos : 0<η) (balls : Disjoint (ball (K.curve a) η) (ball (K.curve b) η)) :
    ∃ s f, a<s ∧ s<f ∧ f<b ∧
      LinearIndependent ℝ ![K.curve a-K.curve b,K.curve s-K.curve b,K.curve f-K.curve b] ∧
      K.curve s∈ball (K.curve a) η ∧ K.curve f∈ball (K.curve b) η ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<s ∧ f<p.2 ∧
      (∀ t∈Icc s f, dist (K.curve s) (K.curve p.1)≤dist (K.curve t) (K.curve p.1)) ∧
      (∀ t∈Icc s f, dist (K.curve f) (K.curve p.2)≤dist (K.curve t) (K.curve p.2)) ∧
      (simpleClosure K p.1 p.2 →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve a) η ∪ ball (K.curve b) η, J x=x) ∧
          J '' closedArc K p.1 p.2=trimmedLoop K p.1 s f p.2) := by
  obtain ⟨s,f,sa,sf,fb,ind,hs,hf,near⟩ := uniform_two_end_trim_fixing_chord K np ab span pos balls
  refine ⟨s,f,sa,sf,fb,ind,hs,hf,?_⟩
  filter_upwards [near] with p h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro sc
  obtain ⟨J,fixed,im,_⟩ := h.2.2.2.2 sc
  exact ⟨J,fixed,im⟩

end
end Trefoil.EndpointBall
