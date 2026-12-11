import TrexagonCompat
import Trefoil.LocalCrossingBox
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private Frame crossingCoordinates from Trefoil.PhysicalCrossingChart
open private inset from Trefoil.LocalCrossingBox

theorem crossingCoordinates_smooth (e d j k shift : ℝ) (he : e≠0) :
    ContDiff ℝ 1 (crossingCoordinates e d j k shift he) ∧
      ContDiff ℝ 1 (crossingCoordinates e d j k shift he).symm := by
  have hre : ContDiff ℝ 1 (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
  constructor
  · apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun x : Fin 3 → ℝ =>
        (1-(x 1-j*x 2+x 2-shift)/e)/2)
      try simp only [div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘
        (fun x : Fin 3 → ℝ => (x 2/(2*e),
          x 0-d*x 2-k*((x 1-j*x 2+x 2-shift)/e)*(x 2/e))))
      apply Complex.equivRealProdCLM.symm.contDiff.comp
      try simp only [div_eq_mul_inv]
      fun_prop
  · change ContDiff ℝ 1 (fun p : ℝ × ℂ =>
        ![p.2.im + d*(2*e*p.2.re) + k*(e*(1-2*p.1)/e)*(2*e*p.2.re/e),
          e*(1-2*p.1)+j*(2*e*p.2.re)-2*e*p.2.re+shift, 2*e*p.2.re])
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp
    all_goals try simp only [div_eq_mul_inv]
    all_goals fun_prop

theorem crossingInset_smooth (h k : ℝ) (hp : 0<h) :
    ContDiff ℝ 1 (inset h k hp) ∧ ContDiff ℝ 1 (inset h k hp).symm := by
  have hre : ContDiff ℝ 1 (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
  constructor
  · apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun p : ℝ × ℂ => 1/2+h*(p.1-1/2))
      try simp only [div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘
        (fun p : ℝ × ℂ => (h*p.2.re,h*p.2.im+2*k*(1-h^2)*(1-2*p.1)*p.2.re)))
      apply Complex.equivRealProdCLM.symm.contDiff.comp
      try simp only [div_eq_mul_inv]
      fun_prop
  · apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun p : ℝ × ℂ => 1/2+(p.1-1/2)/h)
      try simp only [div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘
        (fun p : ℝ × ℂ => (p.2.re/h,(p.2.im-2*k*(1-h^2)*((1-2*p.1)/h)*(p.2.re/h))/h)))
      apply Complex.equivRealProdCLM.symm.contDiff.comp
      try simp only [div_eq_mul_inv]
      fun_prop

end
end Trefoil.Tangle
