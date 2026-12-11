import IntrexagonOriginalArcCone436
import IntrexagonNewConeAlgebra436

/-!
# The corner obstruction on original source arcs

A secant from the first marked point into the open opposite corner produces
six original vertices. The secant need not reach the far edge of that corner.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private independent_three shift_pair from GoodPlaneExtraction
noncomputable section

/-- Perturb two original points to turn a positive corner incidence into one
transverse piercing, while keeping their strict source order. -/
theorem side_six_of_corner_incidence {K : AnalyticKnot} (np : ¬ LiesInPlane K)
    {a l r b s k w α β γ : ℝ} {P : Space} (hs : s∈Ioo a l)
    (hk : k∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (atP : P=edge (K.curve a) (K.curve b) w)
    (hα : 0<α) (hβ : 0<β) (hγ : 0<γ) (sum : α+β+γ=1)
    (bary : edge (K.curve a) (K.curve s) k=α • P+β • K.curve b+γ • K.curve r)
    (ind : LinearIndependent ℝ ![deriv K.curve s,K.curve b-P,K.curve r-P]) :
    SideSix K a l r b P := by
  classical
  let B := K.curve b
  let R := K.curve r
  let A := K.curve a
  let E := K.curve s
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  let v : Fin 3 → Space := ![deriv K.curve s,B-P,R-P]
  have bv : (basis : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (j : Fin 3) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (basis.coord j)
  have coord (i j : Fin 3) : N j (v i)=if i=j then 1 else 0 := by
    rw [←bv]; simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have bp : N 0 (B-P)=0 := by simpa [v] using! coord 1 0
  have rp : N 0 (R-P)=0 := by simpa [v] using! coord 2 0
  have derivOne : N 0 (deriv K.curve s)=1 := by simpa [v] using! coord 0 0
  have nn : N 0≠0 := by intro e; simp [e] at derivOne
  let H (x : ℝ) := N 0 (K.curve x-P)
  have heightEdge (A B : Space) (t : ℝ) : N 0 (edge A B t-P)=
      (1-t)*N 0 (A-P)+t*N 0 (B-P) := by
    rw [show edge A B t-P=(1-t) • (A-P)+t • (B-P) by unfold edge; module]
    simp
  have hA : H a=0 := by
    have e := heightEdge A B w
    rw [←atP,sub_self,map_zero,bp,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (sub_pos.mpr hw.2).ne'
  have hE : H s=0 := by
    have point : edge A E k-P=β • (B-P)+γ • (R-P) := by
      change edge (K.curve a) (K.curve s) k-P=_
      rw [bary,show α=1-β-γ by linarith]; module
    have e := congrArg (N 0) point
    rw [heightEdge, show N 0 (A-P)=0 from hA] at e
    simp only [map_add,map_smul,bp,rp,smul_zero,add_zero,mul_zero,zero_add,
      smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hk.1.ne'
  have ku : k<1 := hk.2
  let invD := ((K.analytic s trivial).contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num)
  have dh : HasStrictDerivAt H 1 s := by
    have e := (N 0).hasStrictFDerivAt.comp_hasStrictDerivAt s (invD.sub_const P)
    simpa only [H,Function.comp_def,derivOne] using! e
  let equiv := dh.hasStrictFDerivAt_equiv (by norm_num : (1:ℝ)≠0)
  let inv := equiv.localInverse H _ s
  have invLim : Tendsto inv (𝓝 0) (𝓝 s) := hE ▸ equiv.localInverse_tendsto
  have undo : ∀ᶠ z in 𝓝 (0:ℝ), H (inv z)=z := hE ▸ equiv.eventually_right_inverse
  let target (x : ℝ) := -(1-k)*H x/k
  have contK := (K.analytic.contDiff (n:=1)).continuous
  have ch : Continuous H := (N 0).continuous.comp (contK.sub continuous_const)
  have ct : Continuous target := by unfold target; fun_prop
  have at0 : target a=0 := by simp [target,hA]
  have lim : Tendsto target (𝓝[>] a) (𝓝 0) := at0 ▸ (ct.tendsto a).mono_left nhdsWithin_le_nhds
  let y (x : ℝ) := inv (target x)
  have yLim : Tendsto y (𝓝[>] a) (𝓝 s) := invLim.comp lim
  let q (x : ℝ) := edge (K.curve x) (K.curve (y x)) k-P
  let q0 := edge A E k-P
  have xLim : Tendsto id (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
  have qLim : Tendsto q (𝓝[>] a) (𝓝 q0) := by
    apply ((show Continuous (fun z : ℝ × ℝ => edge (K.curve z.1) (K.curve z.2) k-P) by
      unfold edge; fun_prop).tendsto (a,s)).comp (xLim.prodMk_nhds yLim)
  have eq0 : q0=β • (B-P)+γ • (R-P) := by
    change edge (K.curve a) (K.curve s) k-P=_
    rw [bary,show α=1-β-γ by linarith]; module
  have c1 : N 1 q0=β := by
    rw [eq0,map_add,map_smul,map_smul]
    change β*N 1 (v 1)+γ*N 1 (v 2)=β
    rw [coord,coord]; norm_num [show (2:Fin 3)≠1 by decide]
  have c2 : N 2 q0=γ := by
    rw [eq0,map_add,map_smul,map_smul]
    change β*N 2 (v 1)+γ*N 2 (v 2)=γ
    rw [coord,coord]; norm_num [show (1:Fin 3)≠2 by decide]
  have l1 := ((N 1).continuous.tendsto q0).comp qLim
  have l2 := ((N 2).continuous.tendsto q0).comp qLim
  rw [c1] at l1; rw [c2] at l2
  have fin := finite_plane_hits K np (N 0) nn (N 0 P) a l
  have away : ∀ᶠ x in 𝓝[>] a, H x≠0 := by
    have out : a∈({x∈Icc a l | N 0 (K.curve x)=N 0 P} \ {a})ᶜ := by simp
    have avoid := (fin.diff (t:={a})).isClosed.isOpen_compl.mem_nhds out
    filter_upwards [self_mem_nhdsWithin, (xLim.eventually_lt_const (hs.1.trans hs.2)), Filter.Eventually.filter_mono nhdsWithin_le_nhds avoid] with x hx xl off
    intro zero
    apply off
    exact ⟨⟨⟨(show a<x from hx).le,xl.le⟩, (by simpa [H,map_sub,sub_eq_zero] using! zero)⟩,
      (show x≠a from (show a<x from hx).ne')⟩
  have rightSide : ∀ᶠ x in 𝓝[>] a, a<x := self_mem_nhdsWithin
  obtain ⟨x,xa,xy,yl,nz,hval,pos1,pos2,lt⟩ := (rightSide.and
    ((xLim.eventually_lt yLim hs.1).and ((yLim.eventually_lt_const hs.2).and (away.and
      ((lim.eventually undo).and ((l1.eventually_const_lt hβ).and ((l2.eventually_const_lt hγ).and
        ((l1.add l2).eventually_lt_const (show β+γ<1 by linarith))))))))).exists
  change N 1 (q x)+N 2 (q x)<1 at lt
  have plane := prescribed_chord_height (N 0) P (K.curve x) (K.curve (y x)) hk.1 nz rfl hval
  have on : N 0 (q x)=0 := (plane k).mpr rfl
  have rep := basis.sum_repr (q x)
  rw [Fin.sum_univ_three] at rep
  change N 0 (q x) • basis 0+N 1 (q x) • basis 1+N 2 (q x) • basis 2=q x at rep
  rw [on,zero_smul,zero_add,congrFun bv 1,congrFun bv 2] at rep
  refine ⟨x,y x,xa,xy,yl,k,⟨hk.1,ku⟩,1-N 1 (q x)-N 2 (q x),N 1 (q x),N 2 (q x),
    by linarith,pos1,pos2,by ring,?_,N 0,nn,bp,rp,plane⟩
  change _=(1-N 1 (q x)-N 2 (q x)) • P+N 1 (q x) • B+N 2 (q x) • R
  calc
    _ = P+q x := by unfold q; abel
    _ = P+(N 1 (q x) • (B-P)+N 2 (q x) • (R-P)) := congrArg (P+·) rep.symm
    _ = _ := by module


/-- The manuscript's corner obstruction, with no private-loop assumptions. -/
theorem corner_incidence_supplies_hexagon
    {K : AnalyticKnot} {a l r b s v w : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    (hs : s∈Ioo a l) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w)
    (hit : Intrexagon.NewConeAlgebra.StrictIncidence (K.curve a) (K.curve s)
      P (K.curve b) (K.curve r)) : HasTrefoilHexagon K := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨ga,gl,gr,gb⟩ := cut.hits
  obtain ⟨k,hk,α,β,γ,ap,bp,gp,total,bary⟩ := hit
  change edge (K.curve a) (K.curve s) k = _ at bary
  have onP : G.normal P=G.level := by simp [pa,edge,ga,gb]; ring
  have onE : G.normal (K.curve s)=G.level := by
    have eq := congrArg G.normal bary
    simp only [edge,map_add,map_smul,ga,gb,gr,onP,smul_eq_mul] at eq
    have rel : k*(G.normal (K.curve s)-G.level)=0 := by
      linear_combination eq - G.level*total
    exact sub_eq_zero.mp ((mul_eq_zero.mp rel).resolve_left hk.1.ne')
  have base := G.noThree b a r gb ga gr
    (curve_distinct_short K (by linarith) short).symm
    (curve_distinct_short K rb (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith))
  have shifted := shift_pair hw.2 base
  rw [←pa] at shifted
  have ind : LinearIndependent ℝ ![deriv K.curve s,K.curve b-P,K.curve r-P] :=
    independent_three (G.transverse s onE)
      (by rw [map_sub,gb,onP,sub_self]) (by rw [map_sub,gr,onP,sub_self]) shifted
  have six := side_six_of_corner_incidence (nonplanar_of_cutGeometry cut.privateCut.geometry)
    hs hk hw pa ap bp gp total bary ind
  exact SideDiagram.side_target_of_piercing cut.privateCut.geometry G ga gr gb hv hw pl pa
    (side_rims_single_piercing hv hw pl pa ind six) SideDiagram.standard_torus_identification

end
end Trefoil.OneHole.Extraction
