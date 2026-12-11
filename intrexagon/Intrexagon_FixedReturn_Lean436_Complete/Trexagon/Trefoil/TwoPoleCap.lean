import TrexagonCompat
import Trefoil.SphericalRailMotion
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

namespace Trefoil.EndpointBall
open Set Filter Metric
open scoped Topology
noncomputable section
open private unit from EndpointBall
open private ray norm_ray ray_injective movedDirection moved_ray pair_homeo from Trefoil.SphericalRailMotion

private noncomputable def z (x : Space) : ℂ := ⟨x 1,x 2⟩
private noncomputable def point (h : ℝ) (w : ℂ) : Space := !₂[h,w.re,w.im]
private theorem parts (x : Space) : point (x 0) (z x)=x := by ext i; fin_cases i <;> rfl
private theorem z_point (h : ℝ) (w : ℂ) : z (point h w)=w := Complex.ext rfl rfl
private theorem z_smul (t : ℝ) (x : Space) : z (t • x)=(t:ℂ)*z x := by
  apply Complex.ext <;> simp [z,Complex.mul_re,Complex.mul_im]

private noncomputable def adjust (f g x : Space) : Space :=
  point (x 0+(g 0-f 0)*(z x/z f).re) (z g*(z x/z f))

private theorem adjust_at (f g : Space) (nf : z f≠0) : adjust f g f=g := by
  unfold adjust
  rw [div_self nf,Complex.one_re,mul_one,mul_one,add_sub_cancel]
  exact parts g

private theorem adjust_id (f x : Space) (nf : z f≠0) : adjust f f x=x := by
  unfold adjust
  rw [sub_self,zero_mul,add_zero,show z f*(z x/z f)=z x by field_simp]
  exact parts x

private theorem adjust_smul (f g x : Space) (t : ℝ) : adjust f g (t • x)=t • adjust f g x := by
  have scale : (t:ℂ)*z x/z f=(t:ℂ)*(z x/z f) := by ring
  have vec (h : ℝ) (w : ℂ) : point (t*h) ((t:ℂ)*w)=t • point h w := by
    ext i; fin_cases i <;> simp [point,Complex.mul_re,Complex.mul_im]
  unfold adjust
  rw [z_smul,scale,show z g*((t:ℂ)*(z x/z f))=(t:ℂ)*(z g*(z x/z f)) by ring]
  rw [←vec]; congr 1
  simp only [PiLp.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]; ring

private theorem adjust_back (f g x : Space) (nf : z f≠0) (ng : z g≠0) :
    adjust g f (adjust f g x)=x := by
  have ratio : z (adjust f g x)/z g=z x/z f := by
    rw [adjust,z_point]; field_simp <;> ring
  unfold adjust; change point ((x 0+(g 0-f 0)*(z x/z f).re)+(f 0-g 0)*(z (adjust f g x)/z g).re)
    (z f*(z (adjust f g x)/z g))=x
  rw [ratio,show z f*(z x/z f)=z x by field_simp,show x 0+(g 0-f 0)*(z x/z f).re+(f 0-g 0)*(z x/z f).re=x 0 by ring]
  exact parts x

private theorem adjust_axis (f g x : Space) (hx : z x=0) : adjust f g x=x := by
  unfold adjust; rw [hx,zero_div,mul_zero]; simpa only [Complex.zero_re,mul_zero,add_zero,hx] using! (parts x)

private theorem adjust_nonzero (f g x : Space) (nf : z f≠0) (ng : z g≠0) (nx : x≠0) :
    adjust f g x≠0 := by
  intro eq
  have back := adjust_back f g x nf ng
  rw [eq,adjust_axis _ _ _ (by rfl : z 0=0)] at back
  exact nx back.symm

private theorem z_cont : Continuous z := by
  exact Complex.equivRealProdCLM.symm.continuous.comp (((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 1).continuous).prodMk (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous)

private theorem adjust_cont {D : Type*} [TopologicalSpace D] {f g x : D → Space}
    (cf : Continuous f) (cg : Continuous g) (cx : Continuous x) (nf : ∀ d, z (f d)≠0) :
    Continuous (fun d => adjust (f d) (g d) (x d)) := by
  let L := EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0
  have ck := (z_cont.comp cx).div (z_cont.comp cf) nf
  have ch := (L.continuous.comp cx).add (((L.continuous.comp cg).sub (L.continuous.comp cf)).mul (Complex.continuous_re.comp ck))
  have cw := (z_cont.comp cg).mul ck
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ch
  · exact Complex.continuous_re.comp cw
  · exact Complex.continuous_im.comp cw

private noncomputable def unitMap (f g x : UnitDir) (nf : z f≠0) (ng : z g≠0) : UnitDir :=
  unit (adjust f g x) (adjust_nonzero _ _ _ nf ng (ne_of_mem_sphere x.property one_ne_zero))

private theorem unitMap_back (f g x : UnitDir) (nf : z f≠0) (ng : z g≠0) :
    unitMap g f (unitMap f g x nf ng) ng nf=x := by
  let y := adjust f g x
  have pos : 0<‖y‖ := norm_pos_iff.mpr (adjust_nonzero _ _ _ nf ng (ne_of_mem_sphere x.property one_ne_zero))
  apply Subtype.ext
  change ‖adjust g f (‖y‖⁻¹ • y)‖⁻¹ • adjust g f (‖y‖⁻¹ • y)=_
  rw [adjust_smul,show adjust g f y=x from adjust_back _ _ _ nf ng,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,
    norm_eq_of_mem_sphere,mul_one,inv_inv,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

private theorem sphere_lift (F G : Radius → UnitDir → UnitDir)
    (cf : Continuous (fun p : UnitDir × Radius => F p.2 p.1))
    (cg : Continuous (fun p : UnitDir × Radius => G p.2 p.1))
    (back : ∀ r u, G r (F r u)=u) (forw : ∀ r u, F r (G r u)=u) :
    ∃ H : Space ≃ₜ Space, H 0=0 ∧ (∀ x, ‖H x‖=‖x‖) ∧ ∀ r u, H (ray r u)=ray r (F r u) := by
  let polar := homeomorphUnitSphereProd Space
  let A : (UnitDir × Radius) ≃ₜ (UnitDir × Radius) :=
    ⟨⟨fun p => (F p.2 p.1,p.2),fun p => (G p.2 p.1,p.2),fun p => Prod.ext (back ..) rfl,fun p => Prod.ext (forw ..) rfl⟩,
      cf.prodMk continuous_snd,cg.prodMk continuous_snd⟩
  let V := (polar.trans A).trans polar.symm
  have normed (x : ({0}ᶜ : Set Space)) : ‖(V x:Space)‖=‖(x:Space)‖ := by
    change ‖ray (polar x).2 (F (polar x).2 (polar x).1)‖ = ‖(x:Space)‖
    rw [norm_ray]
    simp [polar]
  have lift (J : ({0}ᶜ : Set Space) ≃ₜ ({0}ᶜ : Set Space)) (normJ : ∀ x, ‖(J x:Space)‖=‖(x:Space)‖) :
      ∃ f : Space → Space, Continuous f ∧ f 0=0 ∧ ∀ x : ({0}ᶜ : Set Space), f x=J x := by
    let f (x : Space) := if h : x≠0 then (J ⟨x,h⟩:Space) else 0
    have nz (x : ({0}ᶜ : Set Space)) : f x=J x := dif_pos x.property
    have zero : f 0=0 := by simp [f]
    refine ⟨f,continuous_iff_continuousAt.mpr ?_,zero,nz⟩
    intro x
    by_cases h : x=0
    · subst x; rw [ContinuousAt,zero]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have eq (y : Space) : ‖f y‖=‖y‖ := by by_cases h : y=0; simp [h,zero]; exact (congrArg norm (nz ⟨y,h⟩)).trans (normJ _)
      simpa only [eq] using! continuous_norm.tendsto' (0:Space) 0 (norm_zero)
    · have on : ContinuousOn f ({0}ᶜ : Set Space) := continuousOn_iff_continuous_restrict.mpr
        ((continuous_subtype_val.comp J.continuous).congr (fun y => (nz y).symm))
      exact (on x h).continuousAt (isOpen_compl_singleton.mem_nhds h)
  obtain ⟨f,fc,fz,fv⟩ := lift V normed
  obtain ⟨g,gc,gz,gv⟩ := lift V.symm (fun x => by simpa using! (normed (V.symm x)).symm)
  have left (x : Space) : g (f x)=x := by
    by_cases z : x=0
    · simp [z,fz,gz]
    · let y : ({0}ᶜ : Set Space) := ⟨x,z⟩
      change g (f y)=_; rw [fv,gv,V.symm_apply_apply]
  have right (x : Space) : f (g x)=x := by
    by_cases z : x=0
    · simp [z,fz,gz]
    · let y : ({0}ᶜ : Set Space) := ⟨x,z⟩
      change f (g y)=_; rw [gv,fv,V.apply_symm_apply]
  let H : Space ≃ₜ Space := ⟨⟨f,g,left,right⟩,fc,gc⟩
  refine ⟨H,fz,?_,?_⟩
  · intro x; by_cases z : x=0
    · simp [z,show H 0=0 from fz]
    · exact (congrArg norm (fv ⟨x,z⟩)).trans (normed _)
  · intro r u
    have h := fv (polar.symm (u,r))
    change H (ray r u)=_
    change f _=_
    rw [show ray r u=(polar.symm (u,r):Space) from rfl,h]
    change (polar.symm (A (polar (polar.symm (u,r)))):Space)=_; rw [polar.apply_symm_apply]; rfl

private noncomputable def pole (i : Fin 3) (s : Bool) : UnitDir :=
  ⟨EuclideanSpace.single i (if s then -1 else 1),by
    rw [mem_sphere,dist_zero_right,PiLp.norm_single]; cases s <;> norm_num⟩

private theorem z_eq_zero {x : UnitDir} (eq : z x=0) :
    x=pole 0 false ∨ x=pole 0 true := by
  have repr : (x:Space)=(x.val 0) • (pole 0 false:Space) := by
    rw [←parts (x:Space),eq]
    ext i; fin_cases i <;> simp [point,pole,PiLp.single_apply]
  have size := congrArg norm repr
  rw [norm_smul,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs] at size
  rcases abs_eq (a:=x.val 0) (b:=1) (by norm_num) |>.mp size.symm with h|h
  · left; apply Subtype.ext; simpa [h] using! repr
  · right; apply Subtype.ext; rw [repr,h]; ext i; fin_cases i <;> simp [pole,PiLp.single_apply]

private theorem unitMap_cont (f g : C(Radius,UnitDir)) (nf : ∀ r,z (f r)≠0) (ng : ∀ r,z (g r)≠0) :
    Continuous (fun p : UnitDir × Radius => unitMap (f p.2) (g p.2) p.1 (nf p.2) (ng p.2)) := by
  let y (p : UnitDir × Radius) := adjust (f p.2) (g p.2) p.1
  have cy : Continuous y := adjust_cont (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    (continuous_subtype_val.comp (g.continuous.comp continuous_snd)) (continuous_subtype_val.comp continuous_fst) (fun p => nf p.2)
  apply Continuous.subtype_mk
  exact (cy.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (adjust_nonzero _ _ _ (nf p.2) (ng p.2)
    (ne_of_mem_sphere p.1.property one_ne_zero)))).smul cy

private theorem polar_transport (f g : C(Radius,UnitDir)) (nf : ∀ r,z (f r)≠0) (ng : ∀ r,z (g r)≠0) :
    ∃ H : Space ≃ₜ Space, (∀ x, ‖H x‖=‖x‖) ∧ (∀ e r,H (ray r (pole 0 e))=ray r (pole 0 e)) ∧
      (∀ r, H (ray r (f r))=ray r (g r)) ∧ ∀ r, f r=g r → ∀ v, H (ray r v)=ray r v := by
  obtain ⟨H,_,normH,act⟩ := sphere_lift (fun r x => unitMap (f r) (g r) x (nf r) (ng r))
    (fun r x => unitMap (g r) (f r) x (ng r) (nf r)) (unitMap_cont f g nf ng) (unitMap_cont g f ng nf)
    (fun r x => unitMap_back ..) (fun r x => unitMap_back ..)
  have eqn (r : Radius) (x y : UnitDir) (eq : adjust (f r) (g r) x=y) : H (ray r x)=ray r y := by
    rw [act]; apply congrArg (ray r); apply Subtype.ext
    change ‖adjust (f r) (g r) x‖⁻¹ • adjust (f r) (g r) x=_
    rw [eq,norm_eq_of_mem_sphere,inv_one,one_smul]
  refine ⟨H,normH,?_,fun r => eqn r _ _ (adjust_at _ _ (nf r)),?_⟩
  · intro e r; apply eqn; apply adjust_axis; apply Complex.ext <;> simp [z,pole,PiLp.single_apply]
  · intro r eq v; apply eqn; rw [eq]; exact adjust_id _ _ (ng r)

theorem transport_between_two_fixed_rays (n m : UnitDir) (f g : C(Radius,UnitDir))
    (hf : ∀ r, f r≠n ∧ f r≠m) (hg : ∀ r, g r≠n ∧ g r≠m) :
    ∃ H : Space ≃ₜ Space, H 0=0 ∧
      (∀ v∈({n,m} : Set UnitDir), ∀ r : Radius, H (r.val • (v:Space))=r.val • (v:Space)) ∧
      (∀ r : Radius, H (r.val • (f r:Space))=r.val • (g r:Space)) ∧
      ∀ r : Radius, f r=g r → ∀ v : UnitDir, H (r.val • (v:Space))=r.val • (v:Space) := by
  by_cases nm : m=n
  · subst m
    obtain ⟨H,h0,_,fix,send,still⟩ := transport_radial_corner n f g f.continuous g.continuous
      (fun r h => (hf r).1 (Subtype.ext h)) (fun r h => (hg r).1 (Subtype.ext h))
    exact ⟨H,h0,fun v hv => (show v=n by simpa using! hv) ▸ fix,send,still⟩
  let src (e : Bool) : C(Radius,UnitDir) := ContinuousMap.const _ (if e then m else n)
  let dst (e : Bool) : C(Radius,UnitDir) := ContinuousMap.const _ (pole 0 e)
  have distinct (i j : Fin 3) (ne : i≠j) : pole i false≠pole j false := by
    intro eq; have h := congrArg (fun x : UnitDir => (x:Space) i) eq
    simpa [pole,PiLp.single_apply,ne,Ne.symm ne] using! h
  obtain ⟨p,pn,pp⟩ : ∃ p : UnitDir, n≠p ∧ pole 0 false≠p := by
    by_cases h : n=pole 1 false
    · exact ⟨pole 2 false,h ▸ distinct 1 2 (by decide),distinct 0 2 (by decide)⟩
    · exact ⟨pole 1 false,h,distinct 0 1 (by decide)⟩
  have opp : pole 0 true≠pole 0 false := by
    intro eq; have h := congrArg (fun x : UnitDir => (x:Space) 0) eq
    norm_num [pole,PiLp.single_apply] at h
  obtain ⟨U,nu,axes,_⟩ := pair_homeo src dst p (fun _ => pn) (fun _ => pp) (fun _ => nm) (fun _ => opp)
  have moved (a : C(Radius,UnitDir)) (ha : ∀ r,a r≠n ∧ a r≠m) (r : Radius) :
      z (movedDirection U nu a r)≠0 := by
    intro ze
    have no (e : Bool) (away : a r≠src e r) (eq : movedDirection U nu a r=pole 0 e) : False := by
      apply away; apply ray_injective r; apply U.injective
      rw [←moved_ray U nu a r,eq,axes]; rfl
    exact (z_eq_zero ze).elim (no false (ha r).1) (no true (ha r).2)
  let F := movedDirection U nu f
  let G := movedDirection U nu g
  obtain ⟨B,nb,keep,send,still⟩ := polar_transport F G (moved f hf) (moved g hg)
  let H := (U.trans B).trans U.symm
  have H0 : H 0=0 := by
    apply norm_eq_zero.mp
    calc ‖H 0‖ = ‖U (H 0)‖ := (nu _).symm
         _ = ‖B (U 0)‖ := congrArg norm (U.apply_symm_apply _)
         _ = 0 := (nb _).trans ((nu _).trans norm_zero)
  have fix (r : Radius) (x y : UnitDir) (hy : B (U (ray r x))=U (ray r y)) : H (ray r x)=ray r y :=
    U.symm_apply_eq.mpr hy
  have onAxis (e : Bool) (r) : H (ray r (src e r))=ray r (src e r) :=
    fix r _ _ (by rw [axes]; exact keep e r)
  refine ⟨H,H0,?_,?_,?_⟩
  · intro v hv r; rcases hv with h|h
    · exact (show v=n from h) ▸ onAxis false r
    · exact (show v=m from h) ▸ onAxis true r
  · intro r; exact fix r _ _ (by rw [←moved_ray U nu f r,←moved_ray U nu g r]; exact send r)
  · intro r eq v
    have agree : F r=G r := ray_injective r (by rw [show ray r (F r)=_ from moved_ray U nu f r,
      show ray r (G r)=_ from moved_ray U nu g r,eq])
    let k := movedDirection U nu (ContinuousMap.const _ v)
    apply fix r
    have rep : ray r (k r)=U (ray r v) := moved_ray ..
    rw [←rep]; exact still r agree _

theorem straighten_source_arc_fixing_two_rays (f : ℝ → Space) {a b : ℝ} (ab : a<b)
    (cf : Continuous f) (start : f a=0) (order : StrictMonoOn (fun t => ‖f t‖) (Icc a b))
    (n m : UnitDir) (avoid : ∀ v∈({n,m} : Set UnitDir), ∀ t∈Ioc a b, ∀ r : ℝ, 0<r → f t≠r • (v:Space)) :
    ∃ H : Space ≃ₜ Space, (∀ x, ‖f b‖≤‖x‖ → H x=x) ∧
      (∀ v∈({n,m} : Set UnitDir), ∀ r : ℝ, 0≤r → H (r • (v:Space))=r • (v:Space)) ∧
      H '' (f '' Icc a b)=edge 0 (f b) '' Icc (0:ℝ) 1 := by
  apply straighten_source_arc_preserving_rays f ab cf start order _ avoid
  intro d B cd avoidD
  have avoids (r : Radius) : d r≠n ∧ d r≠m :=
    ⟨fun eq => avoidD n (by simp) r (congrArg Subtype.val eq),fun eq => avoidD m (by simp) r (congrArg Subtype.val eq)⟩
  exact transport_between_two_fixed_rays n m ⟨d,cd⟩ (ContinuousMap.const _ (d B)) avoids (fun _ => avoids B)

end
end Trefoil.EndpointBall
