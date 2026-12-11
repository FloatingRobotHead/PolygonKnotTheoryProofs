import TrexagonCompat
import SmoothRibbonInset
import Trefoil.FiberFrame

namespace Trefoil.Tangle
open Set Filter
open scoped Topology
noncomputable section
open private Frame crossingCoordinates from Trefoil.PhysicalCrossingChart

noncomputable def meridianShear (c : ℝ) : ℂ ≃L[ℝ] ℂ :=
  ({ toFun := fun y => ⟨y.re,y.im+c*y.re⟩
     invFun := fun y => ⟨y.re,y.im-c*y.re⟩
     left_inv := by intro y; apply Complex.ext <;> simp
     right_inv := by intro y; apply Complex.ext <;> simp
     map_add' := by intros; apply Complex.ext <;> simp <;> ring
     map_smul' := by intros; apply Complex.ext <;> simp [Complex.real_smul] <;> ring } :
    ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv

@[simp] theorem meridianShear_re (c : ℝ) (y : ℂ) : (meridianShear c y).re=y.re := rfl
@[simp] theorem meridianShear_im (c : ℝ) (y : ℂ) : (meridianShear c y).im=y.im+c*y.re := rfl

noncomputable def meridianAlpha (c : ℝ) : ℂ := ⟨1,c/2⟩
noncomputable def meridianBeta (c : ℝ) : ℂ := ⟨0,c/2⟩

theorem meridianShear_complex_form (c : ℝ) (y : ℂ) :
    meridianShear c y=meridianAlpha c*y+meridianBeta c*(starRingEnd ℂ) y := by
  apply Complex.ext <;> simp [meridianAlpha,meridianBeta] <;> ring

theorem meridianShear_positive_orientation (c : ℝ) :
    ‖meridianBeta c‖<‖meridianAlpha c‖ := by
  have a : ‖meridianAlpha c‖^2=1+(c/2)^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    simp [meridianAlpha,Complex.normSq_apply]
    ring
  have b : ‖meridianBeta c‖^2=(c/2)^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    simp [meridianBeta,Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (meridianAlpha c),norm_nonneg (meridianBeta c)]

noncomputable def crossingCoordinateLinear (e d j : ℝ) (he : e≠0) : (ℝ × ℂ) ≃L[ℝ] Frame :=
  ({ toFun := fun p => ![p.2.im+2*e*d*p.2.re,
        -2*e*p.1+2*e*(j-1)*p.2.re,2*e*p.2.re]
     invFun := fun x => (-(x 1-(j-1)*x 2)/(2*e),
        ⟨x 2/(2*e),x 0-d*x 2⟩)
     left_inv := by
       intro p
       apply Prod.ext
       · dsimp; field_simp [he] <;> ring
       · apply Complex.ext <;> dsimp <;> (try field_simp [he]) <;> ring
     right_inv := by
       intro x
       ext i
       fin_cases i <;> dsimp <;> (try field_simp [he]) <;> ring
     map_add' := by
       intro p q
       ext i
       fin_cases i <;> dsimp <;> ring
     map_smul' := by
       intro t p
       ext i
       fin_cases i <;> simp [Pi.smul_apply,Complex.real_smul] <;> ring } :
    (ℝ × ℂ) ≃ₗ[ℝ] Frame).toContinuousLinearEquiv

theorem crossingCoordinateLinear_family (e : ℝ) (he : e≠0) (d j : C(ℝ,ℝ)) :
    Continuous (fun p : ℝ × (ℝ × ℂ) => crossingCoordinateLinear e (d p.1) (j p.1) he p.2) ∧
    Continuous (fun p : ℝ × Frame => (crossingCoordinateLinear e (d p.1) (j p.1) he).symm p.2) := by
  constructor
  · apply continuous_pi
    intro i
    fin_cases i <;> dsimp [crossingCoordinateLinear] <;> fun_prop
  · apply Continuous.prodMk
    · try dsimp only [crossingCoordinateLinear]
      fun_prop
    · change Continuous (Complex.equivRealProdCLM.symm ∘
        (fun p : ℝ × Frame => (p.2 2/(2*e),p.2 0-d p.1*p.2 2)))
      apply Complex.equivRealProdCLM.symm.continuous.comp
      fun_prop

theorem crossingCoordinates_inverse_normal_form (e d j k sh : ℝ) (he : e≠0)
    (z : ℝ) (y : ℂ) :
    (crossingCoordinates e d j k sh he).symm (z,y)=
      (crossingCoordinates e d j k sh he).symm (1/2,0)+
        crossingCoordinateLinear e d j he
          (z-1/2,meridianShear (2*k*(1-2*z)) y) := by
  ext i
  fin_cases i <;> dsimp [crossingCoordinates,crossingCoordinateLinear,meridianShear] <;>
    field_simp [he] <;> ring

theorem ribbonInset_normal_form (h k : ℝ) (hp : 0<h) (z : ℝ) (y : ℂ) :
    ((ribbonInset h k hp (z,y)).1-1/2,
      meridianShear (2*k*(1-2*(ribbonInset h k hp (z,y)).1))
        (ribbonInset h k hp (z,y)).2)=
      h • (z-1/2,meridianShear (2*(k/h)*(1-2*z)) y) := by
  apply Prod.ext
  · simp [ribbonInset]
  · apply Complex.ext <;> simp [ribbonInset,Complex.real_smul] <;>
      field_simp [hp.ne'] <;> ring

noncomputable def alignReturnLinear : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  ({ toFun := fun p => (p.1,p.2+(p.1:ℂ))
     invFun := fun p => (p.1,p.2-(p.1:ℂ))
     left_inv := by intro p; simp
     right_inv := by intro p; simp
     map_add' := by intro p q; apply Prod.ext <;> simp <;> ring
     map_smul' := by intro t p; apply Prod.ext <;> simp [Complex.real_smul] } :
    (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ)).toContinuousLinearEquiv

noncomputable def packLinear : (ℝ × ℂ) ≃L[ℝ] Space :=
  ({ toFun := fun p => Planar.pack p.1 p.2
     invFun := fun x => (x 0,Planar.side x)
     left_inv := by intro p; simp
     right_inv := Planar.pack_parts
     map_add' := by intro p q; ext i; fin_cases i <;> simp [Planar.pack]
     map_smul' := by intro t p; ext i; fin_cases i <;>
       simp [Planar.pack,Complex.real_smul] } :
    (ℝ × ℂ) ≃ₗ[ℝ] Space).toContinuousLinearEquiv

@[simp] theorem packLinear_apply (p : ℝ × ℂ) : packLinear p=Planar.pack p.1 p.2 := rfl
@[simp] theorem alignReturnLinear_apply (p : ℝ × ℂ) :
    alignReturnLinear p=(p.1,p.2+(p.1:ℂ)) := rfl

end
end Trefoil.Tangle
