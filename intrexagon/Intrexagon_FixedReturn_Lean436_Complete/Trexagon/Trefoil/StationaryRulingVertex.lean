import TrexagonCompat
import Trefoil.GenericSecants

namespace Trefoil
open Set Filter
open scoped Topology
noncomputable section

def vertexDet (K : AnalyticKnot) (p : ℝ × ℝ) :=
  binormalForm (deriv K.curve p.2) (K.curve p.1-K.curve p.2) (deriv K.curve p.1)

theorem vertexDet_analytic (K : AnalyticKnot) (p : ℝ × ℝ) : AnalyticAt ℝ (vertexDet K) p := by
  have v (i : Fin 3) (x : ℝ) : AnalyticAt ℝ (fun y => deriv K.curve y i) x :=
    ((EuclideanSpace.proj (𝕜:=ℝ) i).analyticAt _).comp (K.analytic x trivial).deriv
  have a (i : Fin 3) := (v i p.1).comp (x := p) (f := Prod.fst) analyticAt_fst
  have u (i : Fin 3) := (v i p.2).comp (x := p) (f := Prod.snd) analyticAt_snd
  have d (i : Fin 3) := ((K.coordAt i p.1).comp (x := p) (f := Prod.fst) analyticAt_fst).sub
    ((K.coordAt i p.2).comp (x := p) (f := Prod.snd) analyticAt_snd)
  exact (((((u 1).mul (d 2)).sub ((u 2).mul (d 1))).mul (a 0)).add
    ((((u 2).mul (d 0)).sub ((u 0).mul (d 2))).mul (a 1))).add
    ((((u 0).mul (d 1)).sub ((u 1).mul (d 0))).mul (a 2))

theorem fixed_vertex_not_flat (K : AnalyticKnot) (np : ¬LiesInPlane K) (a u : ℝ) :
    ¬∀ᶠ s in 𝓝 a, vertexDet K (s,u)=0 := by
  classical
  intro flat
  have an : AnalyticOnNhd ℝ (fun s => vertexDet K (s,u)) univ := fun s _ =>
    (vertexDet_analytic K _).comp (f:=fun x : ℝ => (x,u)) (analyticAt_id.prod analyticAt_const)
  have all := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ a) flat
  let V := deriv K.curve u
  obtain ⟨i,vi⟩ : ∃ i : Fin 3, V i≠0 := by by_contra! h; exact K.regular u (by ext j; exact h j)
  let L (j : Fin 3) : Space →L[ℝ] ℝ := V i • EuclideanSpace.proj j - V j • EuclideanSpace.proj i
  let P := L (i+1)
  let Q := L (i+2)
  have dual j k : L j (EuclideanSpace.single k (1:ℝ)) =
      V i*(if k=j then 1 else 0) - V j*(if k=i then 1 else 0) := by simp [L,PiLp.single_apply,eq_comm]
  have qn : Q≠0 := by
    intro h
    have eq := congrArg (fun f : Space →L[ℝ] ℝ => f (EuclideanSpace.single (i+2) (1:ℝ))) h
    change L (i+2) _=0 at eq
    rw [dual] at eq
    exact vi (by simpa [show i+2≠i by fin_cases i <;> decide] using! eq)
  have pn (c : ℝ) : P-c • Q≠0 := by
    intro h
    have eq := congrArg (fun f : Space →L[ℝ] ℝ => f (EuclideanSpace.single (i+1) (1:ℝ))) h
    change L (i+1) _-c*L (i+2) _=0 at eq
    rw [dual,dual] at eq
    exact vi (by simpa [show i+1≠i by fin_cases i <;> decide,show i+1≠i+2 by fin_cases i <;> decide] using! eq)
  let f (N : Space →L[ℝ] ℝ) (s : ℝ) := N (K.curve s-K.curve u)
  have af (N : Space →L[ℝ] ℝ) (s : ℝ) : AnalyticAt ℝ (f N) s := radial_analytic K u s N
  have de (N : Space →L[ℝ] ℝ) (s : ℝ) : deriv (f N) s=N (deriv K.curve s) :=
    (N.hasFDerivAt.comp_hasDerivAt s ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
  obtain ⟨x,gx⟩ : ∃ x, f Q x≠0 := by
    by_contra! h
    have const (s : ℝ) : Q (K.curve s)=Q (K.curve u) := sub_eq_zero.mp (by simpa [f] using! h s)
    exact np ⟨Q,qn,fun s => (const s).trans (const 0).symm⟩
  have wr (s : ℝ) : deriv (f P) s*f Q s-f P s*deriv (f Q) s=0 := by
    rw [de,de]
    have det := all (mem_univ s)
    change vertexDet K (s,u)=0 at det
    have identity : P (deriv K.curve s)*f Q s-f P s*Q (deriv K.curve s) =
        -V i*vertexDet K (s,u) := by
      fin_cases i <;> simp [P,Q,L,f,vertexDet,binormalForm,V] <;> ring
    rw [identity,det,mul_zero]
  let c := f P x / f Q x
  let N := P-c • Q
  have vanish : ∀ᶠ s in 𝓝 x, f N s=0 := by
    filter_upwards [ratio_constant (af P) (af Q) gx wr,(af Q x).continuousAt.eventually_ne gx] with s eq nz
    exact sub_eq_zero.mpr ((div_eq_iff nz).mp eq)
  have anf : AnalyticOnNhd ℝ (f N) univ := fun s _ => af N s
  have flatN := anf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) vanish
  have constant (s : ℝ) : N (K.curve s)=N (K.curve u) := sub_eq_zero.mp (by simpa [f] using! flatN (mem_univ s))
  exact np ⟨N,pn c,fun s => (constant s).trans (constant 0).symm⟩

end
end Trefoil
