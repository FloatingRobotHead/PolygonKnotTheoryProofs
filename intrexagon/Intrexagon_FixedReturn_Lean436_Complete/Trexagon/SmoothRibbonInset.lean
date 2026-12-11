import TrexagonCompat
import SmoothCrossingCharts

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private Frame crossingCoordinates from Trefoil.PhysicalCrossingChart

def ribbonInset (h k : ℝ) (hp : 0<h) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := by
  let F (p : ℝ × ℂ) : ℝ × ℂ := (1/2+h*(p.1-1/2),
    ⟨h*p.2.re,h*p.2.im+2*k*(1-h^2)*(1-2*p.1)*p.2.re⟩)
  let G (p : ℝ × ℂ) : ℝ × ℂ := (1/2+(p.1-1/2)/h,
    ⟨p.2.re/h,(p.2.im-2*k*(1-h^2)*((1-2*p.1)/h)*(p.2.re/h))/h⟩)
  refine {
    toFun := F
    invFun := G
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro p
    apply Prod.ext
    · dsimp [F,G]; field_simp [hp.ne'] <;> ring
    · apply Complex.ext <;> dsimp [F,G] <;> field_simp [hp.ne'] <;> ring
  · intro p
    apply Prod.ext
    · dsimp [F,G]; field_simp [hp.ne'] <;> ring
    · apply Complex.ext <;> dsimp [F,G] <;> field_simp [hp.ne'] <;> ring
  · apply Continuous.prodMk
    · try dsimp only [F]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : ℝ × ℂ =>
        (h*p.2.re,h*p.2.im+2*k*(1-h^2)*(1-2*p.1)*p.2.re))
      fun_prop
  · apply Continuous.prodMk
    · try dsimp only [G]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : ℝ × ℂ =>
        (p.2.re/h,(p.2.im-2*k*(1-h^2)*((1-2*p.1)/h)*(p.2.re/h))/h))
      fun_prop

theorem ribbonInset_family (h : ℝ) (hp : 0<h) (k : C(ℝ,ℝ)) :
    Continuous (fun v : ℝ × (ℝ × ℂ) => ribbonInset h (k v.1) hp v.2) ∧
    Continuous (fun v : ℝ × (ℝ × ℂ) => (ribbonInset h (k v.1) hp).symm v.2) := by
  constructor
  · apply Continuous.prodMk
    · try dsimp only [ribbonInset]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : ℝ × (ℝ × ℂ) =>
        (h*v.2.2.re,h*v.2.2.im+2*k v.1*(1-h^2)*(1-2*v.2.1)*v.2.2.re))
      fun_prop
  · apply Continuous.prodMk
    · try dsimp only [ribbonInset]
      fun_prop
    · apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : ℝ × (ℝ × ℂ) =>
        (v.2.2.re/h,(v.2.2.im-2*k v.1*(1-h^2)*((1-2*v.2.1)/h)*(v.2.2.re/h))/h))
      fun_prop

theorem ribbonInset_smooth (h k : ℝ) (hp : 0<h) :
    ContDiff ℝ 1 (ribbonInset h k hp) ∧ ContDiff ℝ 1 (ribbonInset h k hp).symm := by
  have hre : ContDiff ℝ 1 (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
  constructor
  · apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun p : ℝ × ℂ => 1/2+h*(p.1-1/2))
      simp only [div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘
        (fun p : ℝ × ℂ => (h*p.2.re,h*p.2.im+2*k*(1-h^2)*(1-2*p.1)*p.2.re)))
      apply Complex.equivRealProdCLM.symm.contDiff.comp
      fun_prop
  · apply ContDiff.prodMk
    · change ContDiff ℝ 1 (fun p : ℝ × ℂ => 1/2+(p.1-1/2)/h)
      simp only [div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘
        (fun p : ℝ × ℂ => (p.2.re/h,
          (p.2.im-2*k*(1-h^2)*((1-2*p.1)/h)*(p.2.re/h))/h)))
      apply Complex.equivRealProdCLM.symm.contDiff.comp
      simp only [div_eq_mul_inv]
      fun_prop

theorem ribbonInset_affine_zero (h : ℝ) (hp : 0<h) (p q : ℝ × ℂ) (t : ℝ) :
    ribbonInset h 0 hp ((1-t) • p+t • q)=
      (1-t) • ribbonInset h 0 hp p+t • ribbonInset h 0 hp q := by
  apply Prod.ext
  · simp [ribbonInset]; ring
  · apply Complex.ext <;> simp [ribbonInset,Complex.real_smul] <;> ring

theorem ribbonInset_fiber (h k : ℝ) (hp : 0<h) (z : ℝ) (y : ℂ) (u : ℝ) :
    ribbonInset h k hp (z,u • y)=
      (1/2+h*(z-1/2),u • (ribbonInset h k hp (z,y)).2) := by
  apply Prod.ext
  · rfl
  · apply Complex.ext <;> simp [ribbonInset,Complex.real_smul] <;> ring

theorem crossingCoordinates_inverse_fiber (e d j k sh : ℝ) (he : e≠0)
    (z : ℝ) (y : ℂ) (u : ℝ) :
    (crossingCoordinates e d j k sh he).symm (z,u • y)=
      (1-u) • (crossingCoordinates e d j k sh he).symm (z,0)+
        u • (crossingCoordinates e d j k sh he).symm (z,y) := by
  ext i
  fin_cases i <;> dsimp [crossingCoordinates] <;>
    simp [Pi.smul_apply,Complex.real_smul] <;> ring

end
end Trefoil.Tangle
