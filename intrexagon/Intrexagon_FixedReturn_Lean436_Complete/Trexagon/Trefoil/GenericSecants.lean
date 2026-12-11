import TrexagonCompat
import Trefoil.SingleTangle
import Trefoil.Planarity
import Mathlib.Order.Interval.Set.Infinite

namespace Trefoil
open Set Filter Metric
open scoped Topology

private theorem pencil_forms {d : Space} (nd : d ≠ 0) :
    ∃ P Q : Space →L[ℝ] ℝ, P d = 0 ∧ Q d = 0 ∧ Q ≠ 0 ∧ ∀ c : ℝ, P-c • Q ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! all; exact nd (by ext i; exact all i)
  let j := i+1
  let k := i+2
  have ij : i ≠ j := by fin_cases i <;> decide
  have ik : i ≠ k := by fin_cases i <;> decide
  have jk : j ≠ k := by fin_cases i <;> decide
  let e (n : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) n
  let P := d i • e j - d j • e i
  let Q := d i • e k - d k • e i
  have eval (n m : Fin 3) : e n (EuclideanSpace.single m (1:ℝ)) = if n=m then 1 else 0 := by
    simp [e,PiLp.single_apply,eq_comm]
  refine ⟨P,Q,by change d i*d j-d j*d i=0; ring,by change d i*d k-d k*d i=0; ring,?_,?_⟩
  · intro h
    have a := congrArg (fun N : Space →L[ℝ] ℝ => N (EuclideanSpace.single k (1:ℝ))) h
    apply hi; simpa [Q,eval,ik] using! a
  · intro c h
    have a := congrArg (fun N : Space →L[ℝ] ℝ => N (EuclideanSpace.single j (1:ℝ))) h
    apply hi; simpa [P,Q,eval,ij,jk.symm] using! a

def secantEvents (K : AnalyticKnot) (a l r L R : ℝ) : Set ℝ :=
  {b ∈ Icc L R | ∃ v ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
    edge (K.curve l) (K.curve r) v = edge (K.curve a) (K.curve b) w}

theorem generic_inscribed_secant (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    {a l m n L R : ℝ} (nd : K.curve l ≠ K.curve a) (mn : m<n)
    {forbidden : Set ℝ} (hf : forbidden.Finite) {skip : Set ℝ} (hs : skip.Finite) :
    ∃ r ∈ Ioo m n, r ∉ skip ∧ (secantEvents K a l r L R).Finite ∧
      Disjoint (secantEvents K a l r L R) forbidden ∧
      ∀ b ∈ secantEvents K a l r L R,
        LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a] := by
  classical
  let d := K.curve l-K.curve a
  obtain ⟨P,Q,p0,q0,qn,pn⟩ := pencil_forms (d := d) (sub_ne_zero.mpr nd)
  let f (s : ℝ) := P (K.curve s-K.curve a)
  let g (s : ℝ) := Q (K.curve s-K.curve a)
  have an (N : Space →L[ℝ] ℝ) (s : ℝ) :
      AnalyticAt ℝ (fun x => N (K.curve x-K.curve a)) s :=
    (N.analyticAt _).comp ((K.analytic s trivial).sub analyticAt_const)
  have de (N : Space →L[ℝ] ℝ) (s : ℝ) :
      deriv (fun x => N (K.curve x-K.curve a)) s = N (deriv K.curve s) :=
    (N.hasFDerivAt.comp_hasDerivAt s ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
  let W (s : ℝ) := deriv f s*g s-f s*deriv g s
  have aw : AnalyticOnNhd ℝ W univ := fun s _ =>
    (((an P s).deriv).mul (an Q s)).sub ((an P s).mul (an Q s).deriv)
  have zeros (N : Space →L[ℝ] ℝ) (ne : N ≠ 0) (p q : ℝ) :
      {s ∈ Icc p q | N (K.curve s-K.curve a)=0}.Finite := by
    simpa only [map_sub,sub_eq_zero] using! finite_plane_hits K np N ne (N (K.curve a)) p q
  have someG : ∃ x, g x ≠ 0 := by
    by_contra! h
    exact np ⟨Q,qn,fun s => (sub_eq_zero.mp (by simpa only [g,map_sub] using! h s)).trans
      (sub_eq_zero.mp (by simpa only [g,map_sub] using! h 0)).symm⟩
  have finiteW : {s ∈ Icc L R | W s=0}.Finite := by
    by_contra inf
    obtain ⟨z,_,acc⟩ := (show {s ∈ Icc L R | W s=0}.Infinite from inf).exists_accPt_of_subset_isCompact
      isCompact_Icc (fun _ h => h.1)
    have freq := (frequently_mem_iff_neBot.mpr acc).mono (fun s h => h.2)
    have all := aw.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) freq
    obtain ⟨x,gx⟩ := someG
    let c := f x/g x
    have near := ratio_constant (an P) (an Q) gx (fun s => all (mem_univ s))
    let N := P-c • Q
    have flat : (fun s => N (K.curve s-K.curve a)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [near,(an Q x).continuousAt.eventually_ne gx] with s eq ns
      change f s-c*g s=0
      exact sub_eq_zero.mpr ((div_eq_iff ns).mp eq)
    have eq := (show AnalyticOnNhd ℝ (fun s => N (K.curve s-K.curve a)) univ from fun s _ => an N s).eq_of_eventuallyEq
      (show AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) univ from fun _ _ => analyticAt_const) flat
    have h (s) : N (K.curve s)=N (K.curve a) := sub_eq_zero.mp (by simpa only [map_sub] using! congrFun eq s)
    exact np ⟨N,pn c,fun s => (h s).trans (h 0).symm⟩
  let bad := (fun s => f s/g s) '' ({s ∈ Icc L R | W s=0} ∪ forbidden)
  have avoid := ((finiteW.union hf).image (fun s => f s/g s)).biUnion
    (fun c _ => zeros (P-c • Q) (pn c) m n)
  obtain ⟨r,⟨hr,miss⟩,outside⟩ := (((Ioo_infinite mn).diff ((zeros Q qn m n).union avoid)).diff hs).nonempty
  have gr : g r ≠ 0 := fun h => miss (Or.inl ⟨Ioo_subset_Icc_self hr,h⟩)
  let c := f r/g r
  have good : c ∉ bad := by
    intro h; apply miss; right; apply mem_iUnion₂.mpr
    exact ⟨c,h,Ioo_subset_Icc_self hr,sub_eq_zero.mpr ((div_eq_iff gr).mp rfl)⟩
  let N := P-c • Q
  have nr : N (K.curve r-K.curve a)=0 := sub_eq_zero.mpr ((div_eq_iff gr).mp rfl)
  have nl : N d=0 := by change P d-c*Q d=0; rw [p0,q0]; ring
  have data (b) (hb : b ∈ secantEvents K a l r L R) :
      N (K.curve b-K.curve a)=0 ∧ g b ≠ 0 ∧ f b/g b=c := by
    obtain ⟨_,v,hv,w,hw,cross⟩ := hb
    have vec : w • (K.curve b-K.curve a) = (1-v) • d + v • (K.curve r-K.curve a) := by
      calc
        _ = edge (K.curve a) (K.curve b) w - K.curve a := by dsimp [edge]; module
        _ = _ := by rw [←cross]; dsimp [d,edge]; module
    have normal := congrArg N vec
    simp only [map_smul,map_add,nl,nr,smul_zero,add_zero,smul_eq_mul,mul_zero] at normal
    have nb := (mul_eq_zero.mp normal).resolve_left hw.1.ne'
    have side := congrArg Q vec
    simp only [map_smul,map_add,q0,smul_zero,zero_add,smul_eq_mul,mul_zero] at side
    have gb : g b ≠ 0 := fun h => (mul_ne_zero hv.1.ne' gr) (by change w*g b=v*g r at side; rw [←side,h,mul_zero])
    exact ⟨nb,gb,(div_eq_iff gb).mpr (sub_eq_zero.mp nb)⟩
  refine ⟨r,hr,outside,(zeros N (pn c) L R).subset (fun b hb => ⟨hb.1,(data b hb).1⟩),
    Set.disjoint_left.mpr (fun b hb h => good ⟨b,Or.inr h,(data b hb).2.2⟩),?_⟩
  intro b hb
  obtain ⟨nb,gb,ratio⟩ := data b hb
  have nzW : W b ≠ 0 := fun e => good ⟨b,Or.inl ⟨hb.1,e⟩,ratio⟩
  have velocity : N (deriv K.curve b) ≠ 0 := by
    intro h
    change P (deriv K.curve b)-c*Q (deriv K.curve b)=0 at h
    apply nzW
    change deriv f b*g b-f b*deriv g b=0
    rw [show deriv f b = _ from de P b,show deriv g b = _ from de Q b,(div_eq_iff gb).mp ratio]
    linear_combination g b*h
  let V := K.curve r-K.curve l
  let B := K.curve b-K.curve a
  have nv : N V=0 := by dsimp [V]; rw [show K.curve r-K.curve l=(K.curve r-K.curve a)-d by dsimp [d];abel,map_sub,nr,nl,sub_zero]
  obtain ⟨_,v,hv,w,hw,cross⟩ := hb
  have eq : w • B=d+v • V := by
    calc
      _ = edge (K.curve a) (K.curve b) w-K.curve a := by dsimp [B,edge]; module
      _ = _ := by rw [←cross]; dsimp [d,V,edge]; module
  have qv : Q V ≠ 0 := by
    rw [show V=(K.curve r-K.curve a)-d by dsimp [V,d]; abel,map_sub,q0,sub_zero]; exact gr
  apply Fintype.linearIndependent_iff.mpr
  intro k sum i
  simp only [Fin.sum_univ_three] at sum
  change k 0 • deriv K.curve b+k 1 • V+k 2 • B=0 at sum
  have nbB : N B=0 := nb
  have e := congrArg N sum
  simp only [map_add,map_smul,nv,nbB,map_zero,smul_zero,add_zero,smul_eq_mul,mul_zero] at e
  have k0 := (mul_eq_zero.mp e).resolve_right velocity
  rw [k0,zero_smul,zero_add] at sum
  have combo : (w*k 1+k 2*v) • V+k 2 • d=0 := by
    calc
      _ = w • (k 1 • V)+k 2 • (w • B) := by rw [eq]; module
      _ = w • (k 1 • V+k 2 • B) := by module
      _ = 0 := by rw [sum,smul_zero]
  have fQ := congrArg Q combo
  simp only [map_add,map_smul,q0,smul_zero,add_zero,map_zero,smul_eq_mul,mul_zero] at fQ
  have z := (mul_eq_zero.mp fQ).resolve_right qv
  rw [z,zero_smul,zero_add] at combo
  have k2 := (smul_eq_zero.mp combo).resolve_right (sub_ne_zero.mpr nd)
  rw [k2,zero_mul,add_zero] at z
  have k1 := (mul_eq_zero.mp z).resolve_left hw.1.ne'
  fin_cases i <;> assumption

end Trefoil
