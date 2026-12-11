import TrexagonCompat
import Trefoil.StationaryVertexSites
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Analysis.Calculus.BumpFunction.Basic

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section

structure ChordHeightSite (K : AnalyticKnot) (a t i : ℝ) where
  normal : Space
  transverse : LinearIndependent ℝ ![K.curve t-K.curve a, deriv K.curve i, normal]
  source : ℝ → ℝ
  fraction : ℝ → ℝ
  height : ℝ → ℝ
  continuous_height : Continuous height
  source_at : source t = i
  source_limit : Tendsto source (𝓝 t) (𝓝 i)
  height_at : height t = 0
  neighborhood : Set ℝ
  near_site : neighborhood ∈ 𝓝 i
  contacts : ∀ᶠ s in 𝓝 t, source s ∈ Ioo a s ∧ fraction s ∈ Ioo (0:ℝ) 1 ∧
    K.curve (source s) + height s • normal = edge (K.curve a) (K.curve s) (fraction s) ∧
    ∀ u ∈ neighborhood, ∀ b w : ℝ,
      K.curve u + b • normal = edge (K.curve a) (K.curve s) w →
        u = source s ∧ b = height s ∧ w = fraction s

private theorem continuous_germ_extension (f : ℝ → ℝ) (t : ℝ)
    (regular : ∀ᶠ s in 𝓝 t, ContinuousAt f s) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g =ᶠ[𝓝 t] f := by
  obtain ⟨d,dp,good⟩ := Metric.mem_nhds_iff.mp regular
  let l := t-d/2
  let r := t+d/2
  have lt : l<t := by dsimp [l]; linarith
  have tr : t<r := by dsimp [r]; linarith
  let clip := projIcc l r (lt.trans tr).le
  have cont : ContinuousOn f (Icc l r) := by
    intro s hs
    apply (good (show s ∈ ball t d by
      rw [Real.ball_eq_Ioo]; dsimp [l,r] at hs; constructor <;> linarith [hs.1,hs.2])).continuousWithinAt
  refine ⟨fun s => f (clip s),cont.restrict.comp (LipschitzWith.projIcc (lt.trans tr).le).continuous,?_⟩
  filter_upwards [Ioo_mem_nhds lt tr] with s hs
  exact congrArg f (congrArg Subtype.val (projIcc_of_mem (lt.trans tr).le (Ioo_subset_Icc_self hs)))

theorem chordHeightSite_of_transverse {K : AnalyticKnot} {a t i : ℝ}
    (site : i∈physicalSites K a t)
    (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i]) :
    Nonempty (ChordHeightSite K a t i) := by
  obtain ⟨p,hp,hit⟩ := site.2
  obtain ⟨N,hN⟩ := exists_linearIndependent_snoc_of_lt_finrank ind
    (by simp [finrank_euclideanSpace_fin] : 2 < Module.finrank ℝ Space)
  let v : Fin 3 → Space := ![K.curve t-K.curve a,deriv K.curve i,N]
  have three : LinearIndependent ℝ v := by
    convert! hN using 1
    funext j; fin_cases j <;> rfl
  let B := basisOfLinearIndependentOfCardEqFinrank three
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let L := B.equivFunL
  have bv : (B : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have coord (j k : Fin 3) : L (v j) k = if j=k then 1 else 0 := by
    rw [←bv]; change B.repr (B j) k=_; simp [Finsupp.single_apply]
  let c (k : Fin 3) (s : ℝ) := L (K.curve s-K.curve a) k
  let φ (k : Fin 3) := (ContinuousLinearMap.proj (R:=ℝ) k : (Fin 3 → ℝ) →L[ℝ] ℝ).comp L.toContinuousLinearMap
  have an (k : Fin 3) (s : ℝ) : AnalyticAt ℝ (c k) s :=
    ((φ k).analyticAt _).comp ((K.analytic s trivial).sub analyticAt_const)
  have ct (k : Fin 3) : c k t = if 0=k then 1 else 0 := coord 0 k
  have ci (k : Fin 3) : c k i = p*(if 0=k then 1 else 0) := by
    have eq : K.curve i-K.curve a=p • v 0 := by rw [hit]; dsimp [v,edge]; module
    simp only [c,eq,map_smul,Pi.smul_apply,smul_eq_mul,coord]
  have grad : HasDerivAt (c 1) 1 i := by
    have d := (φ 1).hasFDerivAt.comp_hasDerivAt i ((K.analytic i trivial).differentiableAt.hasDerivAt.sub_const (K.curve a))
    convert! d using 1
    exact (coord 1 1).symm
  have xi : c 0 i ≠ 0 := by simpa [ci] using! hp.1.ne'
  have xt : c 0 t ≠ 0 := by simp [ct]
  let ray (u : ℝ) := c 1 u/c 0 u
  have ri : ray i=0 := by simp [ray,ci]
  have rt : ray t=0 := by simp [ray,ct]
  have ar (u : ℝ) (nz : c 0 u ≠ 0) : AnalyticAt ℝ ray u := (an 1 u).div (an 0 u) nz
  have dr : deriv ray i ≠ 0 := by
    rw [show deriv ray i=_ from (grad.div (an 0 i).differentiableAt.hasDerivAt xi).deriv]
    simp [ci,hp.1.ne']
  let strict := ((ar i xi).contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num) |>.hasStrictFDerivAt_equiv dr
  let e := strict.toOpenPartialHomeomorph ray
  have ein : i∈e.source := strict.mem_toOpenPartialHomeomorph_source
  let u (s : ℝ) := e.symm (ray s)
  have et : ray t ∈ e.target := by rw [rt,←ri]; exact e.map_source ein
  have ut : u t=i := by dsimp [u]; rw [rt,←ri]; exact e.left_inv ein
  have cu : ∀ᶠ s in 𝓝 t, ContinuousAt u s := by
    filter_upwards [(an 0 t).continuousAt.eventually_ne xt,
      (ar t xt).continuousAt.eventually (e.open_target.mem_nhds et)] with s nz inside
    exact (e.symm.continuousAt inside).comp (ar s nz).continuousAt
  have ul : Tendsto u (𝓝 t) (𝓝 i) := ut ▸ cu.self_of_nhds
  let f (s : ℝ) := c 0 (u s)/c 0 s
  have ft : f t=p := by simp [f,ut,ci,ct]
  have cf : ∀ᶠ s in 𝓝 t, ContinuousAt f s := by
    filter_upwards [cu,(an 0 t).continuousAt.eventually_ne xt] with s good nz
    exact ((an 0 _).continuousAt.comp good).div (an 0 _).continuousAt nz
  let h (s : ℝ) := f s*c 2 s-c 2 (u s)
  have ch : ∀ᶠ s in 𝓝 t, ContinuousAt h s := by
    filter_upwards [cu,cf] with s uc fc
    exact (fc.mul (an 2 s).continuousAt).sub ((an 2 _).continuousAt.comp uc)
  obtain ⟨height,hc,agrees⟩ := continuous_germ_extension h t ch
  have hz : height t=0 := by rw [agrees.self_of_nhds]; simp [h,ut,ct,ci]
  let U := e.source ∩ {w | c 0 w ≠ 0}
  have un : U∈𝓝 i := inter_mem (e.open_source.mem_nhds ein) ((an 0 i).continuousAt.eventually_ne xi)
  refine ⟨⟨N,three,u,f,height,hc,ut,ul,hz,U,un,?_⟩⟩
  have bounds : u t∈Ioo a t := ut ▸ site.1
  filter_upwards [agrees,(an 0 t).continuousAt.eventually_ne xt,
    (ar t xt).continuousAt.eventually (e.open_target.mem_nhds et), ul.eventually un,
    continuousAt_const.eventually_lt cu.self_of_nhds bounds.1,
    cu.self_of_nhds.eventually_lt continuousAt_id bounds.2,
    cf.self_of_nhds.eventually (isOpen_Ioo.mem_nhds (ft.symm ▸ hp))] with s hs nz target inner au us frac
  have xeq : f s*c 0 s=c 0 (u s) := div_mul_cancel₀ _ nz
  have req : ray (u s)=ray s := e.right_inv target
  have yeq : f s*c 1 s=c 1 (u s) := by
    change c 1 (u s)/c 0 (u s)=c 1 s/c 0 s at req
    dsimp only [f]
    have den : c 0 (u s) ≠ 0 := inner.2
    have cross := (div_eq_div_iff den nz).mp req
    field_simp [nz]
    linear_combination -cross
  have criterion (w b k : ℝ) :
      K.curve w+b • N=edge (K.curve a) (K.curve s) k ↔
        ∀ j : Fin 3, c j w+b*(if (2:Fin 3)=j then 1 else 0)=k*c j s := by
    have vector : K.curve w+b • N=edge (K.curve a) (K.curve s) k ↔
        (K.curve w-K.curve a)+b • v 2=k • (K.curve s-K.curve a) := by
      dsimp [v,edge]; constructor <;> intro eq <;> rw [←sub_eq_zero] at eq ⊢ <;> linear_combination (norm := module) eq
    rw [vector,←L.injective.eq_iff,funext_iff]
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord,c]
  refine ⟨⟨au,us⟩,frac,(criterion ..).mpr ?_,?_⟩
  · intro j; fin_cases j
    · simpa using! xeq.symm
    · simpa using! yeq.symm
    · simp [hs,h]
  · intro w hw b k equality
    have eq := (criterion ..).mp equality
    have x : c 0 w=k*c 0 s := by simpa using! eq 0
    have y : c 1 w=k*c 1 s := by simpa using! eq 1
    have kn : k≠0 := fun z => hw.2 (by simpa [z] using! x)
    have sameRay : ray w=ray s := by
      unfold ray; rw [x,y]; field_simp [kn,nz] <;> ring
    have same : w=u s := (e.left_inv hw.1).symm.trans (congrArg e.symm sameRay)
    have fraction : k=f s := by apply (eq_div_iff nz).mpr; simpa [same] using! x.symm
    refine ⟨same,?_,fraction⟩
    have z := eq 2
    simp only [ite_true,mul_one] at z
    rw [hs]; dsimp only [h]; rw [same,fraction] at z; linarith
end
end Trefoil.OneHole.Extraction
