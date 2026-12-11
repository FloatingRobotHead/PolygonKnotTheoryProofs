import TrexagonCompat
import EndpointBall
import CurvedModelClassification

namespace Trefoil.SplitBand
open Set Filter Metric EndpointBall
open scoped Topology RealInnerProductSpace
noncomputable section
open private unit from EndpointBall

private noncomputable def ray (r : Radius) (x : UnitDir) : Space := (r:ℝ) • (x:Space)

private theorem norm_ray (r : Radius) (x : UnitDir) : ‖ray r x‖=r.val := by
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<r.val from r.property),norm_eq_of_mem_sphere,mul_one]

private theorem ray_injective (r : Radius) : Function.Injective (ray r) := by
  intro u v eq
  apply Subtype.ext
  exact (smul_right_injective _ r.property.ne') eq

private noncomputable def movedDirection (U : Space ≃ₜ Space) (normU : ∀ x, ‖U x‖=‖x‖)
    (f : C(Radius,UnitDir)) : C(Radius,UnitDir) where
  toFun r := ⟨r.val⁻¹ • U (ray r (f r)),by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos (show 0<r.val from r.property),normU,norm_ray,inv_mul_cancel₀ r.property.ne']⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val : Continuous (fun r : Radius => r.val)).inv₀
      (fun r => (show 0<r.val from r.property).ne')).smul
      (U.continuous.comp (continuous_subtype_val.smul (continuous_subtype_val.comp f.continuous)))

private theorem moved_ray (U : Space ≃ₜ Space) (normU : ∀ x, ‖U x‖=‖x‖)
    (f : C(Radius,UnitDir)) (r : Radius) : ray r (movedDirection U normU f r)=U (ray r (f r)) := by
  change r.val • r.val⁻¹ • _=_
  rw [smul_smul,mul_inv_cancel₀ r.property.ne',one_smul]

private theorem pair_homeo (f g : Bool → C(Radius,UnitDir)) (pole : UnitDir)
    (avoidF : ∀ r, f false r≠pole) (avoidG : ∀ r, g false r≠pole)
    (disF : ∀ r, f true r≠f false r) (disG : ∀ r, g true r≠g false r) :
    ∃ H : Space ≃ₜ Space, (∀ x, ‖H x‖=‖x‖) ∧
      (∀ e r, H (ray r (f e r))=ray r (g e r)) ∧
      ∀ r, (∀ e, f e r=g e r) → ∀ v, H (ray r v)=ray r v := by
  obtain ⟨A,_,na,_,first,afix⟩ := transport_radial_corner pole (f false) (g false)
    (f false).continuous (g false).continuous (fun r eq => avoidF r (Subtype.ext eq))
    (fun r eq => avoidG r (Subtype.ext eq))
  let n := g false ⟨1,show (0:ℝ)<1 from zero_lt_one⟩
  obtain ⟨U,_,nu,_,anchor,_⟩ := transport_radial_corner pole (g false) (fun _ => n)
    (g false).continuous continuous_const (fun r eq => avoidG r (Subtype.ext eq))
    (fun _ eq => avoidG _ (Subtype.ext eq))
  let V := A.trans U
  have nv (x : Space) : ‖V x‖=‖x‖ := (nu _).trans (na x)
  let h := movedDirection V nv (f true)
  let k := movedDirection U nu (g true)
  have v1 (r) : V (ray r (f false r))=ray r n := (congrArg U (first r)).trans (anchor r)
  have hn (r) : (h r:Space)≠n := by
    intro eq
    exact disF r (ray_injective r (V.injective ((moved_ray V nv (f true) r).symm.trans
      ((congrArg (ray r) (Subtype.ext eq)).trans (v1 r).symm))))
  have kn (r) : (k r:Space)≠n := by
    intro eq
    exact disG r (ray_injective r (U.injective ((moved_ray U nu (g true) r).symm.trans
      ((congrArg (ray r) (Subtype.ext eq)).trans (anchor r).symm))))
  obtain ⟨B,_,nb,bfix,second,still⟩ := transport_radial_corner n h k h.continuous k.continuous hn kn
  let H := V.trans (B.trans U.symm)
  have un (x) : ‖U.symm x‖=‖x‖ := by simpa using! (nu (U.symm x)).symm
  refine ⟨H,fun x => (un _).trans ((nb _).trans (nv x)),?_,?_⟩
  · intro e r
    apply U.injective
    change U (U.symm (B (V (ray r (f e r)))))=U (ray r (g e r))
    rw [U.apply_symm_apply]
    cases e
    · exact (congrArg B (v1 r)).trans ((bfix r).trans (anchor r).symm)
    · exact (congrArg B (moved_ray V nv (f true) r).symm).trans ((second r).trans (moved_ray U nu (g true) r))
  · intro r same v
    have hk : h r=k r := by
      apply ray_injective r
      rw [show ray r (h r)=_ from moved_ray V nv (f true) r, show ray r (k r)=_ from moved_ray U nu (g true) r]
      change U (A ((r:ℝ) • (f true r:Space)))=_
      rw [afix r (same false),same true]; rfl
    let z := U (ray r v)
    have zn : ‖z‖=r.val := (nu _).trans (norm_ray ..)
    let dir : UnitDir := ⟨r.val⁻¹ • z,by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos (show 0<r.val from r.property),zn,inv_mul_cancel₀ r.property.ne']⟩
    have repr : ray r dir=z := by change r.val • r.val⁻¹ • z=z; rw [smul_smul,mul_inv_cancel₀ r.property.ne',one_smul]
    have bkeep : B z=z := (congrArg B repr.symm).trans ((still r hk dir).trans repr)
    change U.symm (B (U (A ((r:ℝ) • (v:Space)))))=_
    rw [afix r (same false)]
    exact (congrArg U.symm bkeep).trans (U.symm_apply_apply _)

private theorem ball_motion (F : Space ≃ₜ Space) (normF : ∀ x, ‖F x‖=‖x‖)
    (b : ℝ) (bp : 0<b) (fixed : ∀ x, b≤‖x‖ → F x=x) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧ H 1=F ∧
      ∀ t x, b≤‖x‖ → H t x=x := by
  let M (G : Space ≃ₜ Space) (t : Time) := if h : t.val=0 then Homeomorph.refl Space else
    let S : Space ≃ₜ Space := Homeomorph.smulOfNeZero t.val h
    (S.symm.trans G).trans S
  have expr (G : Space ≃ₜ Space) (t : Time) (x : Space) (h : t.val≠0) :
      M G t x=t.val • G (t.val⁻¹ • x) := by dsimp only [M]; rw [dif_neg h]; rfl
  have far (G : Space ≃ₜ Space) (fg : ∀ x, b≤‖x‖ → G x=x) (t : Time) (x : Space)
      (bound : t.val*b≤‖x‖) : M G t x=x := by
    by_cases h : t.val=0
    · dsimp only [M]; rw [dif_pos h]; rfl
    have pos : 0<t.val := lt_of_le_of_ne t.property.1 (Ne.symm h)
    rw [expr G t x h,fg,smul_smul,mul_inv_cancel₀ h,one_smul]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,←div_eq_inv_mul,le_div_iff₀ pos]
    rwa [mul_comm]
  have cont (G : Space ≃ₜ Space) (ng : ∀ x, ‖G x‖=‖x‖) (fg : ∀ x, b≤‖x‖ → G x=x) :
      Continuous (fun p : Time × Space => M G p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have ct : Continuous (fun z : Time × Space => z.1.val) := continuous_subtype_val.comp continuous_fst
    by_cases h : p.1.val=0
    · have zero := far G fg p.1 p.2 (by rw [h,zero_mul]; exact norm_nonneg _)
      have estimate (q : Time × Space) : dist (M G q.1 q.2) q.2≤q.1.val*(2*b) := by
        by_cases out : q.1.val*b≤‖q.2‖
        · rw [far G fg _ _ out,dist_self]; exact mul_nonneg q.1.property.1 (by positivity)
        have nz : q.1.val≠0 := fun eq => out (by rw [eq,zero_mul]; exact norm_nonneg _)
        have normM : ‖M G q.1 q.2‖=‖q.2‖ := by
          rw [expr _ _ _ nz,norm_smul,ng,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
            abs_inv,abs_of_nonneg q.1.property.1,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
        linarith [dist_le_norm_add_norm (M G q.1 q.2) q.2,lt_of_not_ge out]
      apply tendsto_iff_dist_tendsto_zero.mpr
      change Tendsto (fun q : Time × Space => dist (M G q.1 q.2) (M G p.1 p.2)) _ _
      rw [zero]
      apply squeeze_zero (fun _ => dist_nonneg)
        (g := fun q : Time × Space => q.1.val*(2*b)+dist q.2 p.2)
      · intro q; exact (dist_triangle _ q.2 _).trans (add_le_add_left (estimate q) _)
      · exact ((ct.mul continuous_const).add (continuous_snd.dist continuous_const)).tendsto' p 0 (by simp [h])
    · have cv := ct.continuousAt.smul (G.continuous.continuousAt.comp ((ct.continuousAt.inv₀ h).smul continuousAt_snd))
      apply cv.congr_of_eventuallyEq
      filter_upwards [ct.continuousAt.eventually_ne h] with q hq
      exact expr G q.1 q.2 hq
  have ni (x) : ‖F.symm x‖=‖x‖ := by simpa using! (normF (F.symm x)).symm
  have fi (x) (hx : b≤‖x‖) : F.symm x=x := F.symm_apply_eq.mpr (fixed x hx).symm
  have inv (t : Time) : (M F t).symm=M F.symm t := by
    dsimp only [M]; by_cases h : t.val=0
    · simp only [dif_pos h]; rfl
    · simp only [dif_neg h]; rfl
  refine ⟨M F,cont F normF fixed,by simpa only [inv] using! cont F.symm ni fi,?_,?_,?_⟩
  · intro x; exact far F fixed 0 x (by simpa using! norm_nonneg x)
  · ext x; simp [expr F 1 x (by norm_num)]
  · intro t x hx; apply far F fixed
    exact (mul_le_of_le_one_left bp.le t.property.2).trans hx

theorem spherical_rail_isotopy {l b : ℝ} (lp : 0<l) (lt : l<b)
    (f g : Bool → C(Icc l b,UnitDir)) (pole : UnitDir)
    (avoidF : ∀ r, f false r≠pole) (avoidG : ∀ r, g false r≠pole)
    (disF : ∀ r, f true r≠f false r) (disG : ∀ r, g true r≠g false r)
    (ends : ∀ e (r : Icc l b), r.val=l ∨ r.val=b → f e r=g e r) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, b≤‖x‖ → H t x=x) ∧ (∀ x, ‖x‖≤l ∨ b≤‖x‖ → H 1 x=x) ∧
      ∀ e (r : Icc l b), H 1 (r.val • (f e r:Space))=r.val • (g e r:Space) := by
  let clip : C(Radius,Icc l b) := ⟨fun r => projIcc l b lt.le r.val,
    (LipschitzWith.projIcc lt.le).continuous.comp continuous_subtype_val⟩
  obtain ⟨H,normH,act,still⟩ := pair_homeo (fun e => (f e).comp clip)
    (fun e => (g e).comp clip) pole (fun r => avoidF _) (fun r => avoidG _) (fun r => disF _) (fun r => disG _)
  have fix (x : Space) (out : ‖x‖≤l ∨ b≤‖x‖) : H x=x := by
    by_cases zero : x=0
    · subst x; exact norm_eq_zero.mp ((normH 0).trans norm_zero)
    let r : Radius := ⟨‖x‖,norm_pos_iff.mpr zero⟩
    have boundary : (clip r).val=l ∨ (clip r).val=b := by
      change (projIcc l b lt.le ‖x‖).val=l ∨ _
      rcases out with low|high
      · exact Or.inl (congrArg Subtype.val (projIcc_of_le_left lt.le low))
      · exact Or.inr (congrArg Subtype.val (projIcc_of_right_le lt.le high))
    have eq : ray r (unit x zero)=x := by change ‖x‖ • ‖x‖⁻¹ • x=x; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr zero),one_smul]
    exact eq ▸ still r (fun e => ends e (clip r) boundary) (unit x zero)
  obtain ⟨J,cf,ci,j0,j1,far⟩ := ball_motion H normH b (lp.trans lt) (fun x hx => fix x (.inr hx))
  refine ⟨J,cf,ci,j0,far,j1 ▸ fix,?_⟩
  · intro e r
    rw [j1]
    let u : Radius := ⟨r.val,lp.trans_le r.property.1⟩
    have eq : clip u=r := projIcc_val lt.le r
    change H (ray u (f e r))=ray u (g e r)
    simpa only [ContinuousMap.comp_apply,eq] using! act e u

theorem unknot_iff_of_spherical_rails {l b : ℝ} (lp : 0<l) (lt : l<b)
    (f g : Bool → C(Icc l b,UnitDir)) (pole : UnitDir)
    (avoidF : ∀ r, f false r≠pole) (avoidG : ∀ r, g false r≠pole)
    (disF : ∀ r, f true r≠f false r) (disG : ∀ r, g true r≠g false r)
    (ends : ∀ e (r : Icc l b), r.val=l ∨ r.val=b → f e r=g e r)
    (outside : Set Space) (clear : ∀ x∈outside, ‖x‖≤l ∨ b≤‖x‖) :
    let knot (s : Bool → C(Icc l b,UnitDir)) :=
      outside ∪ ⋃ e, range (fun r : Icc l b => r.val • (s e r:Space))
    IsUnknot (knot f) ↔ IsUnknot (knot g) := by
  obtain ⟨H,cf,ci,z,_,fix,act⟩ := spherical_rail_isotopy lp lt f g pole avoidF avoidG disF disG ends
  have fixed : H 1 '' outside=outside := (image_congr (g:=id) (fun x hx => fix x (clear x hx))).trans (image_id _)
  have iso : AmbientIsotopic (outside ∪ ⋃ e, range (fun r : Icc l b => r.val • (f e r:Space)))
      (outside ∪ ⋃ e, range (fun r : Icc l b => r.val • (g e r:Space))) := by
    refine ⟨H,cf,ci,z,?_⟩
    change H 1 '' (outside ∪ _) = _
    rw [image_union,fixed,image_iUnion]
    congr 1
    apply iUnion_congr
    intro e
    rw [←range_comp]
    exact congrArg range (funext (act e))
  exact ⟨fun u => iso.symm.trans u,fun u => iso.trans u⟩

end
end Trefoil.SplitBand
