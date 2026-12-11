import TrexagonCompat
import StationaryEndpointSourceCuts
import FocusCasesGerms
import Trefoil.IncidenceChart

namespace Trefoil.FocusCases
open Set Filter Metric Cone
open scoped Topology
noncomputable section
variable {K : AnalyticKnot}

private theorem analytic_power_factor {g : ℝ → ℝ} (cg : ContinuousAt g 0)
    (n : ℕ) {f : ℝ → ℝ} (af : AnalyticAt ℝ f 0)
    (eq : f =ᶠ[𝓝 0] fun x => x^n*g x) : AnalyticAt ℝ g 0 := by
  induction n generalizing f with
  | zero => exact af.congr (by simpa using! eq)
  | succ n ih =>
    have zero : f 0 = 0 := by simpa using! eq.self_of_nhds
    have order : (1:ℕ) ≤ af.order := ENat.one_le_iff_ne_zero.mpr (fun z => af.order_eq_zero_iff.mp z zero)
    obtain ⟨k,ak,fac⟩ := (natCast_le_analyticOrderAt af (n:=1)).mp order
    have off : k =ᶠ[𝓝[≠] 0] fun x => x^n*g x := by
      filter_upwards [fac.filter_mono nhdsWithin_le_nhds,eq.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x hk hx ne
      apply mul_left_cancel₀ (show x ≠ 0 from ne)
      calc x*k x = f x := by simpa only [sub_zero,pow_one,smul_eq_mul] using! hk.symm
           _ = _ := by rw [hx,pow_succ]; ring
    have atZero := tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[≠] (0:ℝ))
      ak.continuousAt.continuousWithinAt ((continuousAt_id.pow n).mul cg).continuousWithinAt off
    apply ih ak
    rw [←nhdsNE_sup_pure 0]
    exact Filter.eventually_sup.mpr ⟨off,atZero⟩

private theorem analytic_simple_root (f : ℝ × ℝ → ℝ) {b : ℝ}
    (af : AnalyticAt ℝ f (0,b)) (atRoot : f (0,b)=0)
    (nz : deriv (fun v => f (0,v)) b ≠ 0) :
    ∃ v : ℝ → ℝ, AnalyticAt ℝ v 0 ∧ v 0 = b ∧
      ∀ᶠ r in 𝓝 (0:ℝ), f (r,v r)=0 ∧ deriv (fun u => f (r,u)) (v r) ≠ 0 := by
  let F (p : ℝ × ℝ) := (p.1,f p)
  have AF : AnalyticAt ℝ F (0,b) := analyticAt_fst.prod af
  let L := fderiv ℝ F (0,b)
  have dF : HasFDerivAt F L (0,b) := AF.differentiableAt.hasFDerivAt
  have first (v : ℝ × ℝ) : (L v).1 = v.1 :=
    congrArg (fun l : (ℝ × ℝ) →L[ℝ] ℝ => l v)
      (dF.fst.unique (hasFDerivAt_fst (𝕜:=ℝ) (p:=(0,b))))
  have slice (x y : ℝ) : HasDerivAt (fun v : ℝ => (x,v)) (0,1) y :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have dz := (af.differentiableAt.hasFDerivAt.comp_hasDerivAt b (slice 0 b)).deriv
  have snd : (L (0,1)).2 ≠ 0 := by
    have vel := (dF.snd.comp_hasDerivAt b (slice 0 b)).deriv
    change deriv (fun v => f (0,v)) b = (L (0,1)).2 at vel
    rwa [←vel]
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    have x : v.1 = 0 := (first v).symm.trans (congrArg Prod.fst zero)
    have repr : v = v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp [x]
    have yz := congrArg Prod.snd zero
    rw [repr,map_smul] at yz
    exact Prod.ext x ((mul_eq_zero.mp yz).resolve_right snd)
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt F iso.toContinuousLinearMap (0,b) :=
    (AF.contDiffAt (n:=1)).hasStrictFDerivAt' dF (by norm_num)
  let e := strict.toOpenPartialHomeomorph F
  have src : (0,b) ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have origin : F (0,b) = (0,0) := Prod.ext rfl atRoot
  have inv : AnalyticAt ℝ e.symm (0,0) := origin ▸ e.analyticAt_symm' (i:=iso) src AF strict.hasFDerivAt.fderiv
  let v (r : ℝ) := (e.symm (r,0)).2
  have line : AnalyticAt ℝ (fun r : ℝ => (r,(0:ℝ))) 0 := analyticAt_id.prod analyticAt_const
  have av : AnalyticAt ℝ v 0 := analyticAt_snd.comp (inv.comp_of_eq line rfl)
  have v0 : v 0 = b := (congrArg (fun p => (e.symm p).2) origin.symm).trans (congrArg Prod.snd (e.left_inv src))
  have par : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have target := par.eventually (e.open_target.mem_nhds (origin ▸ e.map_source src))
  have along : Tendsto (fun r => (r,v r)) (𝓝 0) (𝓝 (0,b)) :=
    continuousAt_id.tendsto.prodMk_nhds (v0 ▸ av.continuousAt.tendsto)
  have dc : ContinuousAt (fun p => fderiv ℝ f p (0,1)) (0,b) :=
    (continuous_id.clm_apply (continuous_const (y:=((0,1) : ℝ × ℝ)))).continuousAt.comp af.fderiv.continuousAt
  have dn := dc.eventually_ne (show fderiv ℝ f (0,b) (0,1) ≠ 0 from dz ▸ nz)
  refine ⟨v,av,v0,?_⟩
  filter_upwards [target,along.eventually dn,along.eventually af.eventually_analyticAt] with r hr derivNe an
  have eq := e.right_inv hr
  have x : (e.symm (r,0)).1 = r := congrArg Prod.fst eq
  have y : f (e.symm (r,0)) = 0 := congrArg Prod.snd eq
  have pair : e.symm (r,0) = (r,v r) := Prod.ext x rfl
  rw [pair] at y
  exact ⟨y, (an.differentiableAt.hasFDerivAt.comp_hasDerivAt (v r) (slice r (v r))).deriv.symm ▸ derivNe⟩

private theorem lateral_plane_analytic {c q : ℝ} (A : LateralHit K c q 1) :
    ∀ j : Fin 3, AnalyticAt ℝ (fun e => A.endpointPlaneCoefficients e j) 0 := by
  have shift (j : Fin 3) : AnalyticAt ℝ (fun s : ℝ => K.curve (c+s) j) 0 := by
    exact (K.coordAt j (c+0)).comp (analyticAt_const.add analyticAt_id)
  have vel := analytic_power_factor A.vel_cont 1 (shift 1) (by simpa only [pow_one] using! A.germ.mono fun _ p => p.1)
  have ht := analytic_power_factor A.ht_cont 2 (shift 2) (A.germ.mono fun _ p => p.2)
  have vm : AnalyticAt ℝ (fun e : ℝ => A.velocity (-e)) 0 := vel.comp_of_eq analyticAt_id.neg (neg_zero)
  have hm : AnalyticAt ℝ (fun e : ℝ => A.height (-e)) 0 := ht.comp_of_eq analyticAt_id.neg (neg_zero)
  have xm : AnalyticAt ℝ (fun e : ℝ => K.curve (c-e) 0) 0 :=
    (K.coordAt 0 (c-0)).comp (analyticAt_const.sub analyticAt_id)
  intro j
  fin_cases j
  · exact ((vm.mul ht).add (hm.mul vel)).neg.div analyticAt_const (by norm_num : (2:ℝ)≠0)
  · exact ((hm.mul (shift 0)).sub (xm.mul ht)).div analyticAt_const (by norm_num : (2:ℝ)≠0)
  · exact ((xm.mul vel).add (vm.mul (shift 0))).div analyticAt_const (by norm_num : (2:ℝ)≠0)

theorem cubic_endpoint_plane_roots {c t q : ℝ} (A : LateralHit K c q 1)
    (P : FocalHit K t 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ v : ℝ → ℝ, AnalyticAt ℝ v 0 ∧ v 0 ≠ 0 ∧
      (v 0)^3 * P.vertical 0 = (A.velocity 0)^2/(q*(1-q)) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),
        scaledPlane (r^3) (A.endpointPlaneCoefficients (r^3)) (K.curve (t+r^2*v r))=0 ∧
        scaledPlane (r^3) (A.endpointPlaneCoefficients (r^3)) (deriv K.curve (t+r^2*v r))≠0 := by
  let C := A.endpointPlaneCoefficients
  have shift (j : Fin 3) : AnalyticAt ℝ (fun s : ℝ => K.curve (t+s) j) 0 :=
    (K.coordAt j (t+0)).comp (analyticAt_const.add analyticAt_id)
  have ay := analytic_power_factor P.lat_cont 2 (shift 1) (P.germ.mono fun _ h => h.1)
  have az := analytic_power_factor P.vert_cont 3 (shift 2) (P.germ.mono fun _ h => h.2)
  let H := (A.velocity 0)^2/(q*(1-q))
  have height : H ≠ 0 := div_ne_zero (pow_ne_zero 2 A.transverse)
    (mul_ne_zero hq.1.ne' (sub_pos.mpr hq.2).ne')
  let b := cubeRoot (H / P.vertical 0)
  have cube : b^3 * P.vertical 0 = H := by
    rw [show b^3 = H/P.vertical 0 from cubeRoot_cube _,div_mul_cancel₀ _ P.exits]
  have bn : b ≠ 0 := by intro z; apply height; rw [←cube,z]; ring
  have cx : C 0 0 = -A.velocity 0 * A.height 0 := by rw [show C 0 = _ from A.endpointPlaneCoefficients_zero]; rfl
  have cz : C 0 2 = q * A.velocity 0 := by rw [show C 0 = _ from A.endpointPlaneCoefficients_zero]; rfl
  have czne : C 0 2 ≠ 0 := cz ▸ mul_ne_zero hq.1.ne' A.transverse
  have balance : C 0 0 + C 0 2 * H = 0 := by
    rw [cx,cz,A.quadratic]
    dsimp [H]
    field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne'] <;> ring
  let f (p : ℝ × ℝ) := C (p.1^3) 0 * K.curve (t+p.1^2*p.2) 0 +
    p.1*C (p.1^3) 1*p.2^2*P.lateral (p.1^2*p.2) + C (p.1^3) 2*p.2^3*P.vertical (p.1^2*p.2)
  have azero : ∀ u : ℝ, f (0,u) = C 0 0 + C 0 2 * (u^3 * P.vertical 0) := by
    intro u
    simp [f,P.level,mul_assoc]
  have f0 : f (0,b)=0 := by rw [azero,cube,balance]
  have df : deriv (fun u => f (0,u)) b ≠ 0 := by
    have expr : (fun u => f (0,u)) = fun u => C 0 0 + C 0 2*(u^3*P.vertical 0) := funext azero
    rw [expr,(((hasDerivAt_pow 3 b).mul_const (P.vertical 0)).const_mul (C 0 2) |>.const_add (C 0 0)).deriv]
    exact mul_ne_zero czne (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ bn)) P.exits)
  have arg : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1^2*p.2) (0,b) :=
    (analyticAt_fst.pow 2).mul analyticAt_snd
  have arg0 : (0:ℝ)^2*b = 0 := by ring
  have coeff (j : Fin 3) : AnalyticAt ℝ (fun p : ℝ × ℝ => C (p.1^3) j) (0,b) :=
    (lateral_plane_analytic A j).comp_of_eq (analyticAt_fst.pow 3) (by norm_num)
  have af : AnalyticAt ℝ f (0,b) := ((coeff 0).mul ((shift 0).comp_of_eq arg arg0) |>.add
    (((analyticAt_fst.mul (coeff 1)).mul (analyticAt_snd.pow 2)).mul (ay.comp_of_eq arg arg0))).add
    (((coeff 2).mul (analyticAt_snd.pow 3)).mul (az.comp_of_eq arg arg0))
  obtain ⟨v,av,v0,root⟩ := analytic_simple_root f af f0 df
  refine ⟨v,av,v0 ▸ bn,v0 ▸ cube,?_⟩
  have time : Tendsto (fun r : ℝ => r^2*v r) (𝓝 0) (𝓝 0) := by
    simpa using! (continuousAt_id.pow 2 |>.mul av.continuousAt).tendsto
  obtain ⟨U,good,op,mem⟩ := _root_.mem_nhds_iff.mp P.germ
  have graph : Tendsto (fun r : ℝ => (r,v r)) (𝓝 0) (𝓝 (0,b)) :=
    continuousAt_id.tendsto.prodMk_nhds (v0 ▸ av.continuousAt.tendsto)
  filter_upwards [root.filter_mono nhdsWithin_le_nhds,
    (time.eventually (op.mem_nhds mem)).filter_mono nhdsWithin_le_nhds,
    (graph.eventually af.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r solved interior an pos
  have rp : 0 < r := pos
  let N : Space →L[ℝ] ℝ := planeForm !₂[(r^3)^2*C (r^3) 0,r^3*C (r^3) 1,C (r^3) 2]
  have localEq : (fun u => N (K.curve (t+r^2*u))) =ᶠ[𝓝 (v r)] fun u => r^6 * f (r,u) := by
    have hc : ContinuousAt (fun u : ℝ => r^2*u) (v r) :=
      (continuousAt_const (y := r^2)).mul continuousAt_id
    have entry := hc.eventually (op.mem_nhds interior)
    filter_upwards [entry] with u hu
    obtain ⟨y,z⟩ := good hu
    change scaledPlane (r^3) (C (r^3)) (K.curve (t+r^2*u)) = _
    dsimp [scaledPlane,f]
    simp only [id_eq] at y z
    rw [y,z]
    ring
  refine ⟨by simpa only [solved.1,mul_zero] using! localEq.self_of_nhds,?_⟩
  have path : HasDerivAt (fun u : ℝ => t+r^2*u) (r^2) (v r) := by
    simpa using! (((hasDerivAt_id (v r)).const_mul (r^2)).const_add t)
  have physical := (N.hasFDerivAt.comp_hasDerivAt _
    (K.analytic _ trivial).differentiableAt.hasDerivAt).comp (v r) path
  have unit : HasDerivAt (fun u : ℝ => (r,u)) (0,1) (v r) := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have normalized := ((an.differentiableAt.hasFDerivAt.comp_hasDerivAt (v r) unit).differentiableAt.hasDerivAt).const_mul (r^6)
  have eq := (physical.congr_of_eventuallyEq localEq.symm).unique normalized
  change N (deriv K.curve (t+r^2*v r)) * r^2 = r^6 * deriv (fun u => f (r,u)) (v r) at eq
  intro singular
  change N (deriv K.curve (t+r^2*v r)) = 0 at singular
  rw [singular,zero_mul] at eq
  exact (mul_ne_zero (pow_ne_zero 6 rp.ne') solved.2) eq.symm

end
end Trefoil.FocusCases
