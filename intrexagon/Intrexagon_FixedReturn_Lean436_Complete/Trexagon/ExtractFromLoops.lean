import Mathlib.Analysis.Calculus.MeanValue
import TrexagonCompat
import InscribedTrefoilWithHole

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology

theorem finite_tangent_levels (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    (N : Space →L[ℝ] ℝ) (nn : N≠0) (lo hi : ℝ) :
    {c : ℝ | ∃ t∈Icc lo hi, N (K.curve t)=c ∧ N (deriv K.curve t)=0}.Finite := by
  let g (t : ℝ) := N (deriv K.curve t)
  let critical := {t∈Icc lo hi | g t=0}
  have finite : critical.Finite := by
    by_contra inf
    obtain ⟨z,_,acc⟩ := (show critical.Infinite from inf).exists_accPt_of_subset_isCompact
      isCompact_Icc (fun _ h => h.1)
    have A : AnalyticOnNhd ℝ g univ := fun t _ => (N.analyticAt _).comp (K.analytic t trivial).deriv
    have zero := A.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ z) ((frequently_mem_iff_neBot.mpr acc).mono fun t ht => ht.2)
    let h (t : ℝ) := N (K.curve t)
    have d (s : ℝ) : HasDerivAt h (g s) s :=
      N.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).differentiableAt.hasDerivAt
    apply np
    refine ⟨N,nn,fun t => ?_⟩
    exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun s _ => (d s).differentiableAt.differentiableWithinAt)
      (fun s _ => (d s).deriv.trans (zero (mem_univ s))) (mem_univ t) (mem_univ 0)
  apply (finite.image (fun t => N (K.curve t))).subset
  rintro c ⟨t,ht,rfl,d⟩
  exact ⟨t,⟨ht,d⟩,rfl⟩

noncomputable def SideHit (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
  ∃ s∈Ioo a l, ∃ t∈Ioo (0:ℝ) 1, ∃ c∈Ioo (0:ℝ) 1,
    edge (K.curve a) (K.curve s) t = edge (K.curve b) (K.curve r) c

noncomputable def CurvedHit (K : AnalyticKnot) (a l r b ε : ℝ) : Prop :=
  ∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ t∈Ioo (0:ℝ) 1,
    edge (K.curve a) (K.curve s) t =
      (ε/2) • K.curve b + (ε/2) • K.curve r + (1-ε) • K.curve f

private theorem arc_compact (K : AnalyticKnot) (s t : ℝ) : IsCompact (closedArc K s t) :=
  (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
    (isCompact_Icc.image (show Continuous (edge (K.curve t) (K.curve s)) by unfold edge; fun_prop))

noncomputable def DisplacedOriginalHits (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
  let H := Homeomorph.subRight (K.curve a)
  let S := H '' closedArc K a l
  let T := H '' closedArc K r b
  let M := (1/2:ℝ) • (K.curve b+K.curve r)-K.curve a
  ∃ δ>0, ∀ t∈Ioo (0:ℝ) δ, Disjoint S (shifted M t '' T) ∧
    ∃ u∈Icc (0:ℝ) 1, ∃ x∈S, ∃ y∈T, u • x=shifted M t y

theorem extraction_of_displaced_hits {K : AnalyticKnot} {a l r b : ℝ} (al : a<l) (rb : r<b)
    (hits : DisplacedOriginalHits K a l r b) :
    SideHit K a l r b ∨ ∃ δ∈Ioc (0:ℝ) 1, ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε := by
  classical
  let A := K.curve a
  let L := K.curve l
  let B := K.curve b
  let R := K.curve r
  let S := closedArc K a l
  let T := closedArc K r b
  let H := Homeomorph.subRight A
  let M := (1/2:ℝ) • (B+R)
  have ha : A∈S := Or.inl ⟨a,⟨le_rfl,al.le⟩,rfl⟩
  obtain ⟨δ,hδ,all⟩ := hits
  by_cases side : SideHit K a l r b
  · exact Or.inl side
  refine Or.inr ⟨min δ 1,⟨lt_min hδ zero_lt_one,min_le_right ..⟩,?_⟩
  intro ε he
  have ep := he.1
  have eu := he.2.trans_le (min_le_right ..)
  obtain ⟨clear,t,ht,_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,meet⟩ :=
    all ε ⟨ep,he.2.trans_le (min_le_left ..)⟩
  change t • (x-A) = shifted (M-A) ε (y-A) at meet
  have posEq : edge A x t=shifted M ε y := by
    calc
      edge A x t = A+t • (x-A) := by unfold edge; module
      _ = shifted M ε y := by rw [meet]; unfold shifted; module
  have outside : edge A x t ∉ S := by
    intro m
    apply Set.disjoint_left.mp clear (mem_image_of_mem H m)
    exact ⟨H y,mem_image_of_mem _ hy,by change shifted (M-A) ε (y-A)=edge A x t-A; rw [←meet]; unfold edge; module⟩
  have ti : t∈Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; exact outside (by simpa [edge] using! ha)
    · rintro rfl; exact outside (by simpa [edge] using! hx)
  have base (c : ℝ) (hc : c∈Icc (0:ℝ) 1) : edge A (edge L A c) t∈S := by
    apply Or.inr; refine ⟨1-t*(1-c),⟨?_,?_⟩,?_⟩
    · nlinarith [mul_nonneg ht.1 hc.1,ht.2]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hc.2)]
    · unfold edge; module
  obtain ⟨s,hs,ex⟩ : ∃ s∈Ioo a l, K.curve s=x := by
    rcases hx with ⟨s,hs,rfl⟩|⟨c,hc,rfl⟩
    · refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩,rfl⟩
      · rintro rfl; exact outside (by convert! ha using 1; unfold edge A; module)
      · rintro rfl; exact outside (by simpa [edge] using! base 0 (by simp))
    · exact (outside (base c hc)).elim
  have avoid (c : ℝ) (hc : c∈Icc (0:ℝ) 1) (e : y=edge B R c) : False := by
    apply side
    refine ⟨s,hs,t,ti,(1-ε)*c+ε/2,⟨?_,?_⟩,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr eu.le) hc.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr eu.le) (sub_nonneg.mpr hc.2)]
    · rw [ex,posEq,e]; unfold shifted M edge; module
  rcases hy with ⟨f,hf,rfl⟩|⟨c,hc,e⟩
  · have fi : f∈Ioo r b := by
      refine ⟨lt_of_le_of_ne hf.1 ?_,lt_of_le_of_ne hf.2 ?_⟩
      · rintro rfl; exact avoid 1 (by simp) (by simp [edge,R])
      · rintro rfl; exact avoid 0 (by simp) (by simp [edge,B])
    exact ⟨s,hs,f,fi,t,ti,ex ▸ posEq.trans (shifted_midpoint_weights R B _ ⟨ep,eu⟩).2.2.2⟩
  · exact (avoid c hc e.symm).elim

theorem extraction_dichotomy {K : AnalyticKnot} {a l r b : ℝ} (pair : NonsplitQuad K a l r b) :
    SideHit K a l r b ∨ ∃ δ∈Ioc (0:ℝ) 1, ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε := by
  classical
  obtain ⟨al,_,rb,_,_,_,_,_,apart,ns⟩ := pair
  let A := K.curve a
  let L := K.curve l
  let B := K.curve b
  let R := K.curve r
  let S := closedArc K a l
  let T := closedArc K r b
  let H := Homeomorph.subRight A
  let M := (1/2:ℝ) • (B+R)
  have ha : A∈S := Or.inl ⟨a,⟨le_rfl,al.le⟩,rfl⟩
  have notsep : ¬SphereSeparated (H '' S) (H '' T) := by
    rintro ⟨G,d,dp,hs,ht⟩
    exact ns ⟨H.trans G,d,dp,fun x hx => hs (mem_image_of_mem _ hx),fun x hx => ht (mem_image_of_mem _ hx)⟩
  obtain ⟨δ,hδ,all⟩ := displaced_radial_hit_clear ((arc_compact K a l).image H.continuous)
    ((arc_compact K r b).image H.continuous) ((Set.nonempty_of_mem ha).image H)
    ((disjoint_image_iff H.injective).mpr apart) notsep (M-A)
  exact extraction_of_displaced_hits al rb ⟨δ,hδ,all⟩

theorem before_side_in_triangle {A B R E P : Space} {t w c : ℝ}
    (ht : t∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hc : c∈Ioo (0:ℝ) 1)
    (atP : P=edge A B w) (hit : edge A E t=edge B R c) :
    ∃ k∈Ioo (0:ℝ) t, ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=1 ∧
      edge A E k=α • P+β • B+γ • R := by
  let α := (1-c)/4
  let η := α*(1-w)
  let β := (1-η)*(1-c)-α*w
  let γ := (1-η)*c
  have ap : 0<α := by dsimp [α]; linarith [hc.2]
  have au : α<1/4 := by dsimp [α]; linarith [hc.1]
  have ep : 0<η := mul_pos ap (sub_pos.mpr hw.2)
  have eu : η<1/4 := by dsimp [η]; nlinarith [mul_pos ap hw.1]
  have bp : 0<β := by
    dsimp [β]; nlinarith [mul_pos (show (0:ℝ)<1/2-η by linarith) (sub_pos.mpr hc.2),
      mul_pos ap (sub_pos.mpr hw.2),show 4*α=1-c by dsimp [α]; ring]
  have gp : 0<γ := mul_pos (by linarith) hc.1
  refine ⟨(1-η)*t,⟨mul_pos (by linarith) ht.1,by nlinarith [mul_pos ep ht.1]⟩,α,β,γ,ap,bp,gp,?_,?_⟩
  · dsimp [β,γ,η]; ring
  · calc
      edge A E ((1-η)*t) = η • A + (1-η) • edge A E t := by unfold edge; module
      _ = α • P+β • B+γ • R := by rw [hit,atP]; unfold edge; dsimp [β,γ,η]; module

noncomputable def SideSix (K : AnalyticKnot) (a l r b : ℝ) (P : Space) : Prop :=
  ∃ x y : ℝ, a<x ∧ x<y ∧ y<l ∧
    ∃ k∈Ioo (0:ℝ) 1, ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=1 ∧
      edge (K.curve x) (K.curve y) k=α • P+β • K.curve b+γ • K.curve r ∧
      ∃ N : Space →L[ℝ] ℝ, N≠0 ∧ N (K.curve b-P)=0 ∧ N (K.curve r-P)=0 ∧
        ∀ t, N (edge (K.curve x) (K.curve y) t-P)=0 ↔ t=k

theorem side_six_of_transverse_hit {K : AnalyticKnot} (np : ¬ LiesInPlane K)
    {a l r b s t w c : ℝ} {P : Space} (hs : s∈Ioo a l)
    (ht : t∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hc : c∈Ioo (0:ℝ) 1)
    (atP : P=edge (K.curve a) (K.curve b) w)
    (hit : edge (K.curve a) (K.curve s) t=edge (K.curve b) (K.curve r) c)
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
    have e := heightEdge A E t
    rw [hit,heightEdge,bp,rp,show N 0 (A-P)=0 from hA] at e
    simpa [ht.1.ne',H,E] using! e.symm
  obtain ⟨k,hk,α,β,γ,hα,hβ,hγ,sum,bary⟩ := before_side_in_triangle ht hw hc atP hit
  have ku : k<1 := hk.2.trans ht.2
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

structure CutGeometry (K : AnalyticKnot) (a l r b : ℝ) : Prop where
  al : a < l
  lr : l < r
  rb : r < b
  span : b < a + 1
  cross : ∃ v ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
    edge (K.curve l) (K.curve r) v = edge (K.curve a) (K.curve b) w
  tangent : ∃ t ∈ ({a,l,r,b} : Set ℝ), LinearIndependent ℝ
    ![deriv K.curve t,K.curve r-K.curve l,K.curve b-K.curve a]
  apart : Disjoint (closedArc K a l) (closedArc K r b)

theorem cutGeometry_of_nonsplit {K : AnalyticKnot} {a l r b : ℝ}
    (h : NonsplitQuad K a l r b) : CutGeometry K a l r b := by
  obtain ⟨al,lr,rb,span,cross,tangent,_,_,apart,_⟩ := h
  exact ⟨al,lr,rb,span,cross,tangent,apart⟩

noncomputable def CutHits (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
  SideHit K a l r b ∨ ∃ δ ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) δ, CurvedHit K a l r b ε

theorem curved_limit_small_of_geometry {K : AnalyticKnot} {a l r b δ : ℝ}
    (pair : CutGeometry K a l r b) (dpos : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) :
    ∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ t∈Ioo (0:ℝ) 1,
      K.curve f=edge (K.curve a) (K.curve s) t ∧
      ∀ V ∈ 𝓝 (s,f), ∀ η>0, ∃ ε∈Ioo (0:ℝ) (min δ η),
        ∃ s₁∈Ioo a l, ∃ f₁∈Ioo r b, (s₁,f₁)∈V ∧ ∃ t₁∈Ioo (0:ℝ) 1,
          ε < η*(1-t₁-ε) ∧ edge (K.curve a) (K.curve s₁) t₁=
            (ε/2) • K.curve b+(ε/2) • K.curve r+(1-ε) • K.curve f₁ := by
  let eps (n : ℕ) := (δ/2)*(1/((n:ℝ)+1))
  have heps (n : ℕ) : eps n∈Ioo (0:ℝ) δ := by
    have h : 1≤(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have one : 1/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr h
    exact ⟨by dsimp [eps]; positivity, by dsimp [eps]; nlinarith [mul_le_mul_of_nonneg_left one dpos.le]⟩
  have epsLim : Tendsto eps atTop (𝓝 0) := by
    simpa [eps] using! tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ/2)
  choose u hu v hv z hz eq using fun n => hits (eps n) (heps n)
  let box := Icc a l ×ˢ (Icc r b ×ˢ Icc (0:ℝ) 1)
  obtain ⟨q,hq,φ,mono,Q⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
    (x := fun n => (u n,v n,z n)) (fun n => show (u n,v n,z n)∈box from
      ⟨Ioo_subset_Icc_self (hu n),Ioo_subset_Icc_self (hv n),Ioo_subset_Icc_self (hz n)⟩)
  have U := (continuous_fst.tendsto q).comp Q
  have V := ((continuous_fst.comp continuous_snd).tendsto q).comp Q
  have Z := ((continuous_snd.comp continuous_snd).tendsto q).comp Q
  have D := epsLim.comp mono.tendsto_atTop
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have lhs := ((show Continuous (fun p : ℝ × ℝ => edge (K.curve a) (K.curve p.1) p.2) by
    unfold edge; fun_prop).tendsto (q.1,q.2.2)).comp (U.prodMk_nhds Z)
  have rhs := ((show Continuous (fun p : ℝ × ℝ =>
    (p.1/2) • K.curve b+(p.1/2) • K.curve r+(1-p.1) • K.curve p.2) by
    fun_prop).tendsto (0,q.2.1)).comp (D.prodMk_nhds V)
  have hit : edge (K.curve a) (K.curve q.1) q.2.2=K.curve q.2.1 := by
    simpa using! tendsto_nhds_unique_of_eventuallyEq lhs rhs (Eventually.of_forall fun n => eq (φ n))
  have apart := pair.apart
  have off : K.curve q.2.1 ∉ closedArc K a l := fun h =>
    Set.disjoint_left.mp apart h (Or.inl (mem_image_of_mem _ hq.2.1))
  have hA : K.curve a∈closedArc K a l := Or.inl ⟨a,⟨le_rfl,pair.al.le⟩,rfl⟩
  have hE : K.curve q.1∈closedArc K a l := Or.inl (mem_image_of_mem _ hq.1)
  have ht : q.2.2∈Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hq.2.2.1 ?_,lt_of_le_of_ne hq.2.2.2 ?_⟩
    · intro e; exact off (by simpa [←hit,←e,edge] using! hA)
    · intro e; exact off (by simpa [←hit,e,edge] using! hE)
  have hs : q.1∈Ioo a l := by
    refine ⟨lt_of_le_of_ne hq.1.1 ?_,lt_of_le_of_ne hq.1.2 ?_⟩
    · intro e; apply off; rw [←hit,←e]
      convert! hA using 1; unfold edge; module
    · intro e; apply off; rw [←hit,e]
      exact Or.inr ⟨1-q.2.2,⟨by linarith [ht.2],by linarith [ht.1]⟩,by unfold edge; module⟩
  refine ⟨q.1,hs,q.2.1,hq.2.1,q.2.2,ht,hit.symm,?_⟩
  intro O hO η hp
  have bound := (D.add ((Z.add D).const_mul η)).eventually_lt_const
    (show 0+η*(q.2.2+0)<η by nlinarith [mul_pos hp (sub_pos.mpr ht.2)])
  obtain ⟨n,mem,small,close⟩ := (((U.prodMk_nhds V).eventually hO).and ((D.eventually_lt_const hp).and bound)).exists
  change eps (φ n)+η*(z (φ n)+eps (φ n))<η at close
  exact ⟨eps (φ n),⟨(heps _).1,lt_min (heps _).2 small⟩,u _,hu _,v _,hv _,mem,z _,hz _,by linarith,eq _⟩

theorem curved_limit_small {K : AnalyticKnot} {a l r b δ : ℝ}
    (pair : NonsplitQuad K a l r b) (dpos : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) :
    ∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ t∈Ioo (0:ℝ) 1,
      K.curve f=edge (K.curve a) (K.curve s) t ∧
      ∀ V ∈ 𝓝 (s,f), ∀ η>0, ∃ ε∈Ioo (0:ℝ) (min δ η),
        ∃ s₁∈Ioo a l, ∃ f₁∈Ioo r b, (s₁,f₁)∈V ∧ ∃ t₁∈Ioo (0:ℝ) 1,
          ε < η*(1-t₁-ε) ∧ edge (K.curve a) (K.curve s₁) t₁=
            (ε/2) • K.curve b+(ε/2) • K.curve r+(1-ε) • K.curve f₁ :=
  curved_limit_small_of_geometry (cutGeometry_of_nonsplit pair) dpos hits

theorem curved_limit {K : AnalyticKnot} {a l r b δ : ℝ}
    (pair : NonsplitQuad K a l r b) (dpos : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) :
    ∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ t∈Ioo (0:ℝ) 1,
      K.curve f=edge (K.curve a) (K.curve s) t ∧
      ∀ V ∈ 𝓝 (s,f), ∀ η>0, ∃ ε∈Ioo (0:ℝ) (min δ η),
        ∃ s₁∈Ioo a l, ∃ f₁∈Ioo r b, (s₁,f₁)∈V ∧ ∃ t₁∈Ioo (0:ℝ) 1,
          edge (K.curve a) (K.curve s₁) t₁=
            (ε/2) • K.curve b+(ε/2) • K.curve r+(1-ε) • K.curve f₁ := by
  obtain ⟨s,hs,f,hf,t,ht,h,near⟩ := curved_limit_small pair dpos hits
  refine ⟨s,hs,f,hf,t,ht,h,fun O hO η hp => ?_⟩
  obtain ⟨ε,he,x,hx,y,hy,mem,z,hz,_,hit⟩ := near O hO η hp
  exact ⟨ε,he,x,hx,y,hy,mem,z,hz,hit⟩

noncomputable def MissesDisk (X Y F B R : Space) : Prop :=
  ∀ i j k : Time, edge X Y i ≠ edge (edge B R j) F k

private theorem misses_open (B R : Space) :
    IsOpen {p : (Space × Space) × Space | MissesDisk p.1.1 p.1.2 p.2 B R} := by
  let coll : Set (((Space × Space) × Space) × (Time × Time × Time)) :=
    {p | edge p.1.1.1 p.1.1.2 p.2.1 = edge (edge B R p.2.2.1) p.1.2 p.2.2.2}
  have closed : IsClosed coll := by
    apply isClosed_eq <;> unfold edge <;> fun_prop
  have eq : {p : (Space × Space) × Space | MissesDisk p.1.1 p.1.2 p.2 B R} =
      (Prod.fst '' coll)ᶜ := by
    ext p; constructor
    · rintro h ⟨⟨q,i,j,k⟩,mem,rfl⟩
      exact h i j k mem
    · intro h i j k e; exact h ⟨(p,i,j,k),e,rfl⟩
  rw [eq]; exact (isClosedMap_fst_of_compactSpace _ closed).isOpen_compl

private theorem limit_edges_clear {A L R B E F : Space} {v w t : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1)
    (cross : edge L R v=edge A B w) (hit : F=edge A E t)
    (ind : LinearIndependent ℝ ![A-B,R-B,F-B]) :
    MissesDisk A L F B R ∧ MissesDisk E L F B R := by
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  let bv := coe_basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  let N (i : Fin 3) := LinearMap.toContinuousLinearMap (basis.coord i)
  let H (i : Fin 3) (X : Space) := N i (X-B)
  have coord (i j : Fin 3) : N j (![A-B,R-B,F-B] i)=if i=j then 1 else 0 := by
    rw [←bv]; change N j (basis i)=_; simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have ca (i : Fin 3) : H i A=if 0=i then 1 else 0 := by simpa [H] using! coord 0 i
  have cr (i : Fin 3) : H i R=if 1=i then 1 else 0 := by simpa [H] using! coord 1 i
  have cf (i : Fin 3) : H i F=if 2=i then 1 else 0 := by simpa [H] using! coord 2 i
  have cb (i : Fin 3) : H i B=0 := by simp [H]
  have he (i : Fin 3) (X Y : Space) (u : ℝ) :
      H i (edge X Y u)=(1-u)*H i X+u*H i Y := by
    dsimp [H]; rw [show edge X Y u-B=(1-u) • (X-B)+u • (Y-B) by unfold edge; module]; simp
  have cm := congrArg (H 1) cross
  rw [he,he,ca,cr,cb] at cm
  norm_num at cm
  have negL : H 1 L<0 := by
    by_contra! ge
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.2.le) ge,hv.1]
  have neq₁ : (2:Fin 3) ≠ 1 := by decide
  have neq₀ : (2:Fin 3) ≠ 0 := by decide
  have f1 := congrArg (H 1) hit
  rw [he,ca,cf] at f1
  norm_num [neq₁] at f1
  have e1 : H 1 E=0 := f1.resolve_left ht.1.ne'
  have f0 := congrArg (H 0) hit
  rw [he,ca,cf] at f0
  norm_num [neq₀] at f0
  have e0 : H 0 E≠0 := by intro e; rw [e] at f0; linarith [ht.2]
  have general (X : Space) (x1 : H 1 X=0) (x0 : H 0 X≠0) : MissesDisk X L F B R := by
    intro i j k bad
    have h1 := congrArg (H 1) bad
    rw [he,he,he,x1,cb,cr,cf] at h1
    norm_num [neq₁] at h1
    have iz : (i:ℝ)=0 := by
      rcases lt_or_eq_of_le i.property.1 with ip|ez
      swap; exact ez.symm
      nlinarith [mul_neg_of_pos_of_neg ip negL,mul_nonneg (sub_nonneg.mpr k.property.2) j.property.1]
    have h0 := congrArg (H 0) bad
    rw [he,he,he,iz,cb,cr,cf] at h0
    exact x0 (by simpa [neq₀] using! h0)
  exact ⟨general A (by simp [ca]) (by simp [ca]),general E e1 e0⟩

noncomputable def CurvedGeometryAt (K : AnalyticKnot) (a l r b s f z ε : ℝ) : Prop :=
    edge (K.curve a) (K.curve s) z =
      (ε/2) • K.curve b+(ε/2) • K.curve r+(1-ε) • K.curve f ∧
    LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b] ∧
    MissesDisk (K.curve a) (K.curve l) (K.curve f) (K.curve b) (K.curve r) ∧
    MissesDisk (K.curve s) (K.curve l) (K.curve f) (K.curve b) (K.curve r) ∧
    ∃ N : Space →L[ℝ] ℝ, N (K.curve a-K.curve b)=1 ∧
      N (K.curve r-K.curve b)=0 ∧ N (K.curve f-K.curve b)=0 ∧
      ∀ t, N (edge (K.curve a) (K.curve s) t-K.curve b)=0 ↔ t=z

noncomputable def CurvedSix (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
  ∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ z∈Ioo (0:ℝ) 1, ∃ ε∈Ioo (0:ℝ) 1,
    CurvedGeometryAt K a l r b s f z ε

private theorem curved_unique {A B R E F : Space} {z ε : ℝ}
    (ind : LinearIndependent ℝ ![A-B,R-B,F-B])
    (hit : edge A E z=(ε/2) • B+(ε/2) • R+(1-ε) • F) :
    ∃ N : Space →L[ℝ] ℝ, N (A-B)=1 ∧ N (R-B)=0 ∧ N (F-B)=0 ∧
      ∀ t, N (edge A E t-B)=0 ↔ t=z := by
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  let N := LinearMap.toContinuousLinearMap (basis.coord 0)
  have bv := coe_basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have coord (i : Fin 3) : N (![A-B,R-B,F-B] i)=if i=0 then 1 else 0 := by
    rw [←bv]
    change N (basis i)=_
    simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have ca : N (A-B)=1 := by simpa using! coord 0
  have cr : N (R-B)=0 := by simpa using! coord 1
  have cf : N (F-B)=0 := by simpa using! coord 2
  have h (u : ℝ) : N (edge A E u-B)=(1-u)+u*N (E-B) := by
    rw [show edge A E u-B=(1-u) • (A-B)+u • (E-B) by unfold edge; module]
    simp [ca]
  have zero : N (edge A E z-B)=0 := by
    rw [hit,show (ε/2) • B+(ε/2) • R+(1-ε) • F-B=(ε/2) • (R-B)+(1-ε) • (F-B) by module]
    simp [cr,cf]
  have slope : N (E-B)-1≠0 := by
    intro flat
    rw [h,sub_eq_zero.mp flat] at zero
    linarith
  refine ⟨N,ca,cr,cf,fun t => ⟨fun atT => ?_,fun e => e ▸ zero⟩⟩
  rw [h] at atT zero
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (t-z)*(N (E-B)-1)=0 by linear_combination atT-zero)).resolve_right slope

theorem curved_six_small_from_hits {K : AnalyticKnot} {a l r b δ : ℝ}
    {η : ℝ} (ηp : 0<η) (pair : CutGeometry K a l r b) (hp : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) :
    (∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ z∈Ioo (0:ℝ) 1, ∃ ε∈Ioo (0:ℝ) 1,
      ε<η*(1-z-ε) ∧ CurvedGeometryAt K a l r b s f z ε) ∨
    ∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ z∈Ioo (0:ℝ) 1,
      K.curve f=edge (K.curve a) (K.curve s) z ∧
      ¬ LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b] := by
  classical
  obtain ⟨s,hs,f,hf,z,hz,hit,near⟩ := curved_limit_small_of_geometry pair hp hits
  let v (x : ℝ) : Fin 3 → Space := ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve x-K.curve b]
  by_cases ind : LinearIndependent ℝ (v f)
  · have ck := (K.analytic.contDiff (n:=1)).continuous
    have cv : Continuous v := by
      apply continuous_pi; intro i; fin_cases i <;> simp [v] <;> fun_prop
    let M (x y : ℝ) := MissesDisk (K.curve x) (K.curve l) (K.curve y) (K.curve b) (K.curve r)
    obtain ⟨v₀,hv,w,hw,cross⟩ := pair.cross
    obtain ⟨cl₁,cl₂⟩ := limit_edges_clear hv hz cross hit ind
    have good (g : ℝ × ℝ → ℝ) (cg : Continuous g) (c : M (g (s,f)) f) :
        ∀ᶠ p : ℝ × ℝ in 𝓝 (s,f), M (g p) p.2 := by
      have cont : Continuous (fun p : ℝ × ℝ => ((K.curve (g p),K.curve l),K.curve p.2)) := by fun_prop
      exact (cont.tendsto _).eventually ((misses_open _ _).mem_nhds c)
    have cv' : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,f), LinearIndependent ℝ (v p.2) :=
      ((cv.comp continuous_snd).tendsto (s,f)).eventually ind.eventually
    obtain ⟨ε,he,u,hu,g,hg,⟨I,m₁,m₂⟩,t,ht,small,H⟩ := near
      {p | LinearIndependent ℝ (v p.2) ∧ M a p.2 ∧ M p.1 p.2}
      (cv'.and ((good (fun _ => a) continuous_const cl₁).and (good Prod.fst continuous_fst cl₂))) (min 1 η) (lt_min zero_lt_one ηp)
    exact Or.inl ⟨u,hu,g,hg,t,ht,ε,⟨he.1,he.2.trans_le ((min_le_right ..).trans (min_le_left ..))⟩,
      small.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..)
        ((pos_of_mul_pos_right (he.1.trans small) (le_of_lt (lt_min zero_lt_one ηp))).le)),H,I,m₁,m₂,curved_unique I H⟩
  · exact Or.inr ⟨s,hs,f,hf,z,hz,hit,ind⟩

theorem curved_six_small_or_coplanar {K : AnalyticKnot} {a l r b δ : ℝ}
    {η : ℝ} (ηp : 0<η) (pair : NonsplitQuad K a l r b) (hp : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) :
    (∃ s∈Ioo a l, ∃ f∈Ioo r b, ∃ z∈Ioo (0:ℝ) 1, ∃ ε∈Ioo (0:ℝ) 1,
      ε<η*(1-z-ε) ∧ CurvedGeometryAt K a l r b s f z ε) ∨
    ∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ z∈Ioo (0:ℝ) 1,
      K.curve f=edge (K.curve a) (K.curve s) z ∧
      ¬ LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b] :=
  curved_six_small_from_hits ηp (cutGeometry_of_nonsplit pair) hp hits

theorem curved_six_from_hits {K : AnalyticKnot} {a l r b δ : ℝ}
    (pair : CutGeometry K a l r b) (hp : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) :
    CurvedSix K a l r b ∨
    ∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ z∈Ioo (0:ℝ) 1,
      K.curve f=edge (K.curve a) (K.curve s) z ∧
      ¬ LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b] := by
  rcases curved_six_small_from_hits zero_lt_one pair hp hits with ⟨s,hs,f,hf,z,hz,ε,he,_,g⟩|bad
  · exact Or.inl ⟨s,hs,f,hf,z,hz,ε,he,g⟩
  · exact Or.inr bad

theorem curved_six_or_coplanar {K : AnalyticKnot} {a l r b δ : ℝ}
    (pair : NonsplitQuad K a l r b) (hp : 0<δ)
    (hits : ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε) :
    CurvedSix K a l r b ∨
    ∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ z∈Ioo (0:ℝ) 1,
      K.curve f=edge (K.curve a) (K.curve s) z ∧
      ¬ LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b] :=
  curved_six_from_hits (cutGeometry_of_nonsplit pair) hp hits

noncomputable def QuadOutcome (K : AnalyticKnot) (a l r b : ℝ) : Prop :=
  ∃ P : Space, (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      (SideSix K a l r b P ∨ CurvedSix K a l r b ∨
        (∃ s∈Ioo a l, ∃ t∈Ioo (0:ℝ) 1, ∃ c∈Ioo (0:ℝ) 1,
          edge (K.curve a) (K.curve s) t=edge (K.curve b) (K.curve r) c ∧
          ¬ LinearIndependent ℝ ![deriv K.curve s,K.curve b-P,K.curve r-P]) ∨
        (∃ s∈Ioo a l, ∃ f∈Icc r b, ∃ z∈Ioo (0:ℝ) 1,
          K.curve f=edge (K.curve a) (K.curve s) z ∧
          ¬ LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b]))

theorem extraction_at_cut_hits {K : AnalyticKnot} {a l r b : ℝ} (np : ¬ LiesInPlane K)
    (pair : CutGeometry K a l r b) (hits : CutHits K a l r b) :
    QuadOutcome K a l r b := by
  classical
  obtain ⟨v,hv,w,hw,meet⟩ := pair.cross
  let P := edge (K.curve a) (K.curve b) w
  refine ⟨P,⟨v,hv,w,hw,meet.symm,rfl⟩,?_⟩
  rcases hits with ⟨s,hs,t,ht,c,hc,hit⟩|⟨δ,hδ,H⟩
  · by_cases I : LinearIndependent ℝ ![deriv K.curve s,K.curve b-P,K.curve r-P]
    · exact Or.inl (side_six_of_transverse_hit np hs ht hw hc rfl hit I)
    · exact Or.inr (.inr (.inl ⟨s,hs,t,ht,c,hc,hit,I⟩))
  · rcases curved_six_from_hits pair hδ.1 H with six|bad
    · exact Or.inr (.inl six)
    · exact Or.inr (.inr (.inr bad))

theorem extraction_at_quad {K : AnalyticKnot} {a l r b : ℝ} (np : ¬ LiesInPlane K)
    (pair : NonsplitQuad K a l r b) :
    QuadOutcome K a l r b :=
  extraction_at_cut_hits np (cutGeometry_of_nonsplit pair) (extraction_dichotomy pair)

theorem extraction_after_transfer {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve))
    {E : Event K} (orig : OriginalPair E) :
    ∃ i∈E.D.sites, E.b∈secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
      ∀ η>0, ∃ a l r b : ℝ,
        |a-E.a|<η ∧ |l-(E.D.cut i).1|<η ∧ |r-(E.D.cut i).2|<η ∧ |b-E.b|<η ∧
        NonsplitQuad K a l r b ∧ QuadOutcome K a l r b := by
  obtain ⟨i,hi,ev,H⟩ := orig
  refine ⟨i,hi,ev,fun η hη => ?_⟩
  obtain ⟨a,l,r,b,ha,hl,hr,hb,pair⟩ := H η hη
  exact ⟨a,l,r,b,ha,hl,hr,hb,pair,extraction_at_quad (fun p => knotted (planar_unknot K p)) pair⟩

end Trefoil.OneHole.Extraction
