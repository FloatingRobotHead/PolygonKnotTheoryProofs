import TrexagonCompat
import Trefoil.ContactIntervals
import Trefoil.Trisecant

/-! Extension of the existing incidence-rectangle argument to every proper
line incidence, including third points outside the endpoint segment. -/

namespace Trefoil.Intrexagon
open Set Filter
open scoped Topology

theorem incidence_rectangle_planar (K : AnalyticKnot) {I J : Set ℝ} (oI : IsOpen I) (nI : I.Nonempty)
    (oJ : IsOpen J) (nJ : J.Nonempty) (U Z : ℝ × ℝ → ℝ)
    (au : AnalyticOnNhd ℝ U (I ×ˢ J)) (az : AnalyticOnNhd ℝ Z (I ×ˢ J))
    (proper : ∀ a ∈ I, ∀ b ∈ J, Z (a,b) ≠ 0 ∧ Z (a,b) ≠ 1)
    (hits : ∀ a ∈ I, ∀ b ∈ J, K.curve (U (a,b))=edge (K.curve a) (K.curve b) (Z (a,b))) :
    LiesInPlane K := by
  obtain ⟨a,ha⟩ := nI
  let v := deriv K.curve a
  obtain ⟨i,vel⟩ : ∃ i,v i≠0 := by by_contra! h;exact K.regular a (by ext i;exact h i)
  let j := i+1
  let k := i+2
  have ij : i≠j := by dsimp [j];fin_cases i <;> decide
  have ik : i≠k := by dsimp [k];fin_cases i <;> decide
  have jk : j≠k := by dsimp [j,k];fin_cases i <;> decide
  let P (l : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) l
  let X := (v i)⁻¹ • P i
  let Y := P j-v j • X
  let W := P k-v k • X
  let L : Fin 3 → Space →L[ℝ] ℝ := ![X,Y,W]
  let f (l : Fin 3) (s : ℝ) := L l (K.curve s-K.curve a)
  have A (l : Fin 3) : AnalyticOnNhd ℝ (f l) univ := fun s _ => radial_analytic K a s (L l)
  have D (l : Fin 3) : deriv (f l) a=L l v :=
    ((L l).hasFDerivAt.comp_hasDerivAt a ((K.analytic a trivial).differentiableAt.hasDerivAt.sub_const _)).deriv
  have x : X v=1 := inv_mul_cancel₀ vel
  have y : Y v=0 := by change v j-v j*X v=0;rw [x];ring
  have w : W v=0 := by change v k-v k*X v=0;rw [x];ring
  have left {F : ℝ × ℝ → ℝ} (h : AnalyticOnNhd ℝ F (I ×ˢ J)) {t : ℝ} (ht : t ∈ J) :
      DifferentiableAt ℝ (fun b => F (b,t)) a :=
    ((h (a,t) ⟨ha,ht⟩).comp (f := fun x : ℝ => (x,t)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have right {F : ℝ × ℝ → ℝ} (h : AnalyticOnNhd ℝ F (I ×ˢ J)) {t : ℝ} (ht : t ∈ J) :
      DifferentiableAt ℝ (fun b => F (a,b)) t :=
    ((h (a,t) ⟨ha,ht⟩).comp (f := fun x : ℝ => (a,x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  obtain ⟨y₀,w₀,nonzero,plane⟩ := trisecant_rectangle_forces_plane f A oI ha oJ nJ
    (fun l => by simp [f]) ((D 0).trans x) ((D 1).trans y) ((D 2).trans w)
    (fun s t => U (s,t)) (fun s t => Z (s,t)) (fun _ ht => ⟨left au ht,left az ht⟩)
    (fun _ ht => ⟨right au ht,right az ht⟩) (fun t ht => (proper a ha t ht))
    (fun s hs t ht l => by
      dsimp only [f];rw [hits s hs t ht];simp only [edge,map_sub,map_add,map_smul,smul_eq_mul];ring)
  let N := y₀ • Y + w₀ • W
  have zero (t : ℝ) : N (K.curve t-K.curve a)=0 := plane t
  refine ⟨N,?_,fun t => (sub_eq_zero.mp (by simpa only [map_sub] using! zero t)).trans
    (sub_eq_zero.mp (by simpa only [map_sub] using! zero 0)).symm⟩
  intro en
  have test (l : Fin 3) : N (EuclideanSpace.single l 1)=0 := congrArg (fun F : Space →L[ℝ] ℝ => F (EuclideanSpace.single l 1)) en
  rcases nonzero with h|h
  · apply h;simpa [N,Y,W,X,P,PiLp.single_apply,ij,Ne.symm ij,jk,Ne.symm jk] using! test j
  · apply h;simpa [N,Y,W,X,P,PiLp.single_apply,ik,Ne.symm ik,jk,Ne.symm jk] using! test k

end Trefoil.Intrexagon
