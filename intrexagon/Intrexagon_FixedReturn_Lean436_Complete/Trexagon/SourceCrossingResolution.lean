import TrexagonCompat
import Trefoil.CrossedCuts

namespace Trefoil
open Set Filter
open scoped Topology

theorem source_crossing_resolutions (K : AnalyticKnot) {a b l r v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (cross : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    (trans : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∃ s∈Ioo (0:ℝ) 1, ∃ t∈Ioo (0:ℝ) 1, ∃ z : ℝ,
      edge (K.curve a) (K.curve (b+h)) s-edge (K.curve l) (K.curve r) t=z • deriv K.curve b ∧
      (h≠0 → 0<h*z) ∧
      ∀ s' t' z' : ℝ, edge (K.curve a) (K.curve (b+h)) s'-edge (K.curve l) (K.curve r) t'=
        z' • deriv K.curve b → s'=s ∧ t'=t ∧ z'=z := by
  let A := K.curve a
  let B := K.curve b
  let L := K.curve l
  let R := K.curve r
  let V := deriv K.curve b
  let axes : Fin 3 → Space := ![V,R-L,B-A]
  let M := basisOfLinearIndependentOfCardEqFinrank trans
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (M : Fin 3 → Space)=axes := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (i : Fin 3) := LinearMap.toContinuousLinearMap (M.coord i)
  have coeff (i j : Fin 3) : N i (axes j)=if j=i then 1 else 0 := by
    rw [←bv]; simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have decomp (x : Space) : N 0 x • V+N 1 x • (R-L)+N 2 x • (B-A)=x := by
    have H := M.sum_repr x
    rw [Fin.sum_univ_three] at H
    change N 0 x • M 0+N 1 x • M 1+N 2 x • M 2=x at H
    simpa only [congrFun bv 0,congrFun bv 1,congrFun bv 2] using! H
  let X (h : ℝ) := K.curve (b+h)-A
  let g (i : Fin 3) (h : ℝ) := N i (X h)
  have zero (i : Fin 3) : g i 0=if (2:Fin 3)=i then 1 else 0 := by
    simpa [g,X,axes,A,B] using! coeff i 2
  have one : g 2 0=1 := by simp [zero]
  have vanish : g 1 0=0 := by simp [zero,show (2:Fin 3)≠1 by decide]
  have h0 : g 0 0=0 := by simp [zero,show (2:Fin 3)≠0 by decide]
  have cg (i : Fin 3) : Continuous (g i) := by
    have c := (K.analytic.contDiff (n:=1)).continuous
    exact (N i).continuous.comp ((c.comp (continuous_const.add continuous_id)).sub continuous_const)
  let s (h : ℝ) := w/g 2 h
  let t (h : ℝ) := v+s h*g 1 h
  have d2 : g 2 0 ≠ 0 := one.trans_ne one_ne_zero
  have cs : ContinuousAt s 0 := continuousAt_const.div (cg 2).continuousAt d2
  have ct : ContinuousAt t 0 := continuousAt_const.add (cs.mul (cg 1).continuousAt)
  have si : s 0∈Ioo (0:ℝ) 1 := by simpa [s,one] using! hw
  have ti : t 0∈Ioo (0:ℝ) 1 := by simpa [t,vanish] using! hv
  have base : L-A=w • (B-A)-v • (R-L) := by
    calc
      _ = edge L R v-A-v • (R-L) := by unfold edge; module
      _ = _ := by rw [show edge L R v=edge A B w from cross]; unfold edge; module
  have expr (h u j : ℝ) : edge A (K.curve (b+h)) u-edge L R j=
      u • X h-(w • (B-A)+(j-v) • (R-L)) := by
    calc
      _ = u • X h-((L-A)+j • (R-L)) := by unfold edge X; module
      _ = _ := by rw [base]; module
  have NV : N 0 V=1 := by simpa [axes] using! coeff 0 0
  have dh : HasDerivAt (g 0) 1 0 := by
    have shift := (hasDerivAt_id (0:ℝ)).const_add b
    have atB : HasDerivAt K.curve V (b+0) := by
      rw [add_zero]; exact (K.analytic b trivial).differentiableAt.hasDerivAt
    have diff := (N 0).hasFDerivAt.comp_hasDerivAt 0 ((atB.scomp 0 shift).sub_const A)
    simpa [g,X,Function.comp_def,NV,one_smul] using! diff
  have sign : ∀ᶠ h in 𝓝 (0:ℝ), h≠0 → 0<h*g 0 h := by
    have slope := dh.tendsto_slope_zero
    have pos := slope.eventually (isOpen_Ioi.mem_nhds (show (1:ℝ)∈Ioi 0 from by norm_num))
    rw [eventually_nhdsWithin_iff] at pos
    filter_upwards [pos] with h hh ne
    have q := hh ne
    change 0<h⁻¹*(g 0 (0+h)-g 0 0) at q
    rw [zero_add,h0,sub_zero] at q
    have e : h*g 0 h=h^2*(h⁻¹*g 0 h) := by field_simp <;> ring
    rw [e]; exact mul_pos (sq_pos_of_ne_zero ne) q
  filter_upwards [cs.eventually (isOpen_Ioo.mem_nhds si),ct.eventually (isOpen_Ioo.mem_nhds ti),
    (cg 2).continuousAt.eventually_ne d2,sign] with h sh th nz signH
  have sw : s h*g 2 h=w := div_mul_cancel₀ _ nz
  refine ⟨s h,sh,t h,th,s h*g 0 h,?_,?_,?_⟩
  · rw [expr]
    conv_lhs => lhs; rhs; rw [←decomp (X h)]
    change s h • (g 0 h • V+g 1 h • (R-L)+g 2 h • (B-A))-
      (w • (B-A)+(t h-v) • (R-L))=_
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,sw]
    dsimp [t]; module
  · intro ne
    calc
      0 < s h*(h*g 0 h) := mul_pos sh.1 (signH ne)
      _ = _ := by ring
  · intro u j z eq
    rw [expr] at eq
    have obs (i : Fin 3) := congrArg (N i) eq
    have obs' (i : Fin 3) : u*g i h-(w*(if (2:Fin 3)=i then 1 else 0)+
        (j-v)*(if (1:Fin 3)=i then 1 else 0))=z*(if (0:Fin 3)=i then 1 else 0) := by
      have e := obs i
      rw [map_sub,map_smul,map_add,map_smul,map_smul,map_smul] at e
      change u*g i h-(w*N i (axes 2)+(j-v)*N i (axes 1))=z*N i (axes 0) at e
      simpa only [coeff] using! e
    have h₂ := obs' 2
    have h₁ := obs' 1
    have h₀ := obs' 0
    norm_num [show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠0 by decide,
      show (0:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,
      show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide] at h₂ h₁ h₀
    have eu : u=s h := (eq_div_iff nz).mpr (by linarith)
    exact ⟨eu,by dsimp [t]; rw [←eu]; linarith,by rw [←eu]; linarith⟩

end Trefoil
