import TrexagonCompat
import Trefoil.GenericContacts
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

namespace Trefoil
open Set Filter Metric TopologicalSpace
open scoped Topology

namespace AnalyticRoot
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

structure Graph (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  domain : Set X
  isOpen : IsOpen domain
  value : X → ℝ
  analytic : AnalyticOnNhd ℝ value domain

def jet (f : X × ℝ → ℝ) (n : ℕ) (p : X × ℝ) := iteratedDeriv n (fun y => f (p.1,y)) p.2

omit [FiniteDimensional ℝ X] in
theorem jet_analytic {f : X × ℝ → ℝ} {p : X × ℝ} (af : AnalyticAt ℝ f p) (n : ℕ) :
    AnalyticAt ℝ (jet f n) p := by
  induction n generalizing p with
  | zero => simpa [jet] using! af
  | succ n ih =>
    let G := jet f n
    let D := ContinuousLinearMap.apply ℝ ℝ (show X × ℝ from (0,1))
    have prev := ih af
    have near : (jet f (n+1)) =ᶠ[𝓝 p] fun z => D (fderiv ℝ G z) := by
      filter_upwards [prev.eventually_analyticAt] with z hz
      have sl : HasDerivAt (fun v : ℝ => (z.1,v)) (0,1) z.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      simp only [jet,iteratedDeriv_succ]
      exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 sl).deriv
    exact ((D.analyticAt _).comp prev.fderiv).congr near.symm

private theorem simple_graph {g : X × ℝ → ℝ} {x : X} {y : ℝ}
    (ag : AnalyticAt ℝ g (x,y)) (zero : g (x,y)=0) (reg : jet g 1 (x,y)≠0) :
    ∃ (G : Graph X) (U : Set (X × ℝ)), IsOpen U ∧ (x,y)∈U ∧
      ∀ p ∈ U, p.1 ∈ G.domain ∧ (g p=0 → G.value p.1=p.2) := by
  let F (p : X × ℝ) := (p.1,g p)
  have an : AnalyticAt ℝ F (x,y) := analyticAt_fst.prod ag
  let L := fderiv ℝ F (x,y)
  have dF : HasFDerivAt F L (x,y) := an.differentiableAt.hasFDerivAt
  have fstL (v : X × ℝ) : (L v).1=v.1 :=
    congrArg (fun l : (X × ℝ) →L[ℝ] X => l v) (dF.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,y))))
  have sl : HasDerivAt (fun s : ℝ => (x,s)) (0,1) y := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have d := (dF.snd.comp_hasDerivAt y sl).deriv
  change deriv (fun v => g (x,v)) y=(L (0,1)).2 at d
  have nz : (L (0,1)).2≠0 := by rw [←d]; simpa only [jet,iteratedDeriv_one] using! reg
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v eq
    have z : v.1=0 := (fstL v).symm.trans (congrArg Prod.fst eq)
    have rep : v=v.2 • ((0,1) : X × ℝ) := Prod.ext (by simp [z]) (by simp)
    have snd := congrArg Prod.snd eq
    rw [rep,map_smul] at snd
    exact Prod.ext z ((mul_eq_zero.mp snd).resolve_right nz)
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt F iso.toContinuousLinearMap (x,y) :=
    (an.contDiffAt (n:=1)).hasStrictFDerivAt' dF (by norm_num)
  let e := strict.toOpenPartialHomeomorph F
  have mem : (x,y) ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have at0 : F (x,y)=(x,0) := Prod.ext rfl zero
  have inv : AnalyticAt ℝ e.symm (x,0) := by
    rw [←at0]; exact e.analyticAt_symm' (i:=iso) mem an strict.hasFDerivAt.fderiv
  let b (h : X) := (e.symm (h,0)).2
  have ab : AnalyticAt ℝ b x := analyticAt_snd.comp (inv.comp (f := fun h : X => (h,(0:ℝ))) (analyticAt_id.prod analyticAt_const))
  obtain ⟨I,good,op,hI⟩ := _root_.mem_nhds_iff.mp ab.eventually_analyticAt
  refine ⟨⟨I,op,b,fun _ h => good h⟩,e.source ∩ Prod.fst ⁻¹' I,e.open_source.inter (op.preimage continuous_fst),⟨mem,hI⟩,?_⟩
  intro p hp
  refine ⟨hp.2,fun h => ?_⟩
  have eq : F p=(p.1,0) := Prod.ext rfl h
  exact congrArg Prod.snd (show e.symm (p.1,0)=p by rw [←eq]; exact e.left_inv hp.1)

theorem first_nonzero {f : ℝ → ℝ} {y : ℝ} (af : AnalyticAt ℝ f y)
    (zero : f y=0) (nonflat : ¬∀ᶠ u in 𝓝 y, f u=0) :
    ∃ n : ℕ, (∀ j≤n, iteratedDeriv j f y=0) ∧ iteratedDeriv (n+1) f y≠0 := by
  classical
  have existsNZ : ∃ n, iteratedDeriv n f y ≠ 0 := by
    by_contra! flat
    let p := FormalMultilinearSeries.ofScalars ℝ (fun j => iteratedDeriv j f y / j.factorial)
    have hp : HasFPowerSeriesAt f p y := af.hasFPowerSeriesAt
    have eq : p=0 := by funext j; simp [p,flat,FormalMultilinearSeries.ofScalars_eq_zero]
    rw [eq] at hp
    exact nonflat hp.eventually_eq_zero
  generalize e : Nat.find existsNZ = m
  have val := Nat.find_spec existsNZ
  rw [e] at val
  cases m with
  | zero => exact (val (by simpa using! zero)).elim
  | succ n =>
    exact ⟨n,fun j hj => not_not.mp (Nat.find_min existsNZ (show j<Nat.find existsNZ by omega)),val⟩

theorem countable_graphs (f : X × ℝ → ℝ) :
    ∃ atlas : Set (Graph X), atlas.Countable ∧ ∀ (x : X) (y : ℝ),
      AnalyticAt ℝ f (x,y) → f (x,y)=0 → (¬∀ᶠ u in 𝓝 y, f (x,u)=0) →
      ∃ G ∈ atlas, x∈G.domain ∧ G.value x=y := by
  classical
  let Good (n : ℕ) (p : X × ℝ) := AnalyticAt ℝ f p ∧ jet f n p=0 ∧ jet f (n+1) p≠0
  have charts (n : ℕ) (p : {p // Good n p}) := simple_graph (jet_analytic p.property.1 n) p.property.2.1
    (show jet (jet f n) 1 p.val≠0 by simpa only [jet,iteratedDeriv_one,iteratedDeriv_succ] using! p.property.2.2)
  choose G U op mem capture using charts
  choose S ct cover using fun n => isOpen_iUnion_countable (U n) (op n)
  refine ⟨⋃ n, G n '' S n,countable_iUnion (fun n => (ct n).image _),?_⟩
  intro x y af zero nonflat
  obtain ⟨n,van,nz⟩ := first_nonzero (af.comp (f := fun u : ℝ => (x,u)) (analyticAt_const.prod analyticAt_id)) zero nonflat
  let p : {p // Good n p} := ⟨(x,y),af,van n le_rfl,nz⟩
  obtain ⟨q,hq,inU⟩ := mem_iUnion₂.mp ((cover n).symm ▸ (mem_iUnion.mpr ⟨p,mem n p⟩ : (x,y) ∈ ⋃ q, U n q))
  exact ⟨G n q,mem_iUnion.mpr ⟨n,mem_image_of_mem _ hq⟩,(capture n q _ inU).1,(capture n q _ inU).2 (van n le_rfl)⟩

end
end AnalyticRoot
end Trefoil
