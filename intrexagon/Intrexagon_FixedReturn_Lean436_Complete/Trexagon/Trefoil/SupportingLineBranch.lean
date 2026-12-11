import TrexagonCompat
import Trefoil.TransverseContact
import Trefoil.IncidenceChart

namespace Trefoil
open Set Filter
open scoped Topology

theorem transverse_supporting_line_branch (K : AnalyticKnot) (a : ℝ) (p : Space)
    (hz : p 2 ≠ 0)
    (hit : K.curve (p 1) = edge (K.curve a) (K.curve (p 0)) (p 2))
    (indep : transverseHit K a (p 0) (p 1)) :
    ∃ branch : ℝ → Space, AnalyticAt ℝ branch a ∧ branch a = p ∧
      (∀ᶠ h in 𝓝 a, K.curve (branch h 1) =
        edge (K.curve h) (K.curve (branch h 0)) (branch h 2)) ∧
      (∀ᶠ v : ℝ × Space in 𝓝 (a,p), K.curve (v.2 1) =
        edge (K.curve v.1) (K.curve (v.2 0)) (v.2 2) → v.2 = branch v.1) := by
  let P := (a,p)
  let A := ContinuousLinearMap.fst ℝ ℝ Space
  let C (j : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  let D (l : (ℝ × Space) →L[ℝ] ℝ) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv K.curve (l P))).comp l
  have derivAt (l : (ℝ × Space) →L[ℝ] ℝ) :
      HasStrictFDerivAt (fun x => K.curve (l x)) (D l) P :=
    (((K.analytic (l P) trivial).contDiffAt (n := 1)).hasStrictDerivAt_deriv (by norm_num)).hasStrictFDerivAt.comp
      P l.hasStrictFDerivAt
  let f (v : ℝ × Space) := K.curve (v.2 1) - K.curve v.1 -
    v.2 2 • (K.curve (v.2 0) - K.curve v.1)
  have zero (v : ℝ × Space) : f v = 0 ↔ K.curve (v.2 1) =
      edge (K.curve v.1) (K.curve (v.2 0)) (v.2 2) := by
    unfold f edge
    constructor <;> intro h <;> linear_combination (norm := module) h
  let g (v : ℝ × Space) := (v.1, f v)
  let M := D (C 1) - D A -
    (p 2 • (D (C 0) - D A) + (C 2).smulRight (K.curve (p 0) - K.curve a))
  let L := A.prod M
  have dgraw := A.hasStrictFDerivAt.prodMk
    (((derivAt (C 1)).sub (derivAt A)).sub
      ((C 2).hasStrictFDerivAt.smul ((derivAt (C 0)).sub (derivAt A))))
  have dg : HasStrictFDerivAt g L P := dgraw
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h₁ : v.1 = 0 := congrArg Prod.fst hv
    have h₂ : v.2 1 • deriv K.curve (p 1) - v.1 • deriv K.curve a -
        (p 2 • (v.2 0 • deriv K.curve (p 0) - v.1 • deriv K.curve a) +
          v.2 2 • (K.curve (p 0) - K.curve a)) = 0 := congrArg Prod.snd hv
    rw [h₁, zero_smul, sub_zero, sub_zero] at h₂
    have eq : (-(p 2 * v.2 0)) • deriv K.curve (p 0) + v.2 1 • deriv K.curve (p 1) +
        (-v.2 2) • (K.curve (p 0) - K.curve a) = 0 := by
      rw [neg_smul, neg_smul, mul_smul]
      abel_nf at h₂ ⊢
      exact h₂
    obtain ⟨x,y,z⟩ := indep _ _ _ eq
    have x0 := (mul_eq_zero.mp (neg_eq_zero.mp x)).resolve_left hz
    apply Prod.ext h₁
    ext j
    fin_cases j <;> first | exact x0 | exact y | exact neg_eq_zero.mp z
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt g iso.toContinuousLinearMap P := dg
  let e := strict.toOpenPartialHomeomorph g
  have hp : P ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have gp : g P = (a,0) := Prod.ext rfl ((zero P).mpr hit)
  have an (l : (ℝ × Space) →L[ℝ] ℝ) :
      AnalyticAt ℝ (fun x => K.curve (l x)) P := (K.analytic _ trivial).comp (l.analyticAt P)
  have ag : AnalyticAt ℝ g P := analyticAt_fst.prod
    (((an (C 1)).sub (an A)).sub (((C 2).analyticAt P).fun_smul ((an (C 0)).sub (an A))))
  let branch (h : ℝ) := (e.symm (h,0)).2
  have ai : AnalyticAt ℝ e.symm (a,0) := by
    rw [← gp]
    exact e.analyticAt_symm' (i := iso) hp ag strict.hasFDerivAt.fderiv
  have ht : (a,(0 : Space)) ∈ e.target := gp ▸ e.map_source hp
  refine ⟨branch, analyticAt_snd.comp (ai.comp (f := fun h : ℝ => (h,(0 : Space))) (analyticAt_id.prod analyticAt_const)), ?_, ?_, ?_⟩
  · exact congrArg Prod.snd (show e.symm (a,0) = P by rw [← gp]; exact e.left_inv hp)
  · have near := (continuous_id.prodMk (continuous_const (y := (0 : Space)))).continuousAt
        (x := a) |>.eventually (e.open_target.mem_nhds ht)
    filter_upwards [near] with h hh
    have inv : g (e.symm (h,0)) = (h,0) := e.right_inv hh
    have eqA : (e.symm (h,0)).1 = h := congrArg Prod.fst inv
    have eqF := (zero _).mp (congrArg Prod.snd inv)
    simpa only [branch, eqA] using! eqF
  · filter_upwards [e.open_source.mem_nhds hp] with v hv eq
    have img : g v = (v.1,0) := Prod.ext rfl ((zero v).mpr eq)
    exact congrArg Prod.snd (show v = e.symm (v.1,0) by rw [← img]; exact (e.left_inv hv).symm)

end Trefoil
