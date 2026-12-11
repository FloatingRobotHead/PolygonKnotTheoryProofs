import TrexagonCompat
import Trefoil.TorusDiagram

namespace Trefoil.Diagram.StandardMatch
open Real Set

theorem angle_upper_triangle {x y : ℝ} (circle : x^2+y^2=1) (hy : 0≤y) :
    ∃ t : ℝ, cos (2*t)=x ∧ sin (2*t)=y ∧ 0≤cos t ∧ 0≤sin t := by
  have hx₁ : -1≤x := by nlinarith [sq_nonneg y]
  have hx₂ : x≤1 := by nlinarith [sq_nonneg y]
  let t := arccos x / 2
  have at₀ := arccos_nonneg x
  have at₁ := arccos_le_pi x
  have ct : 2*t=arccos x := by dsimp [t]; ring
  refine ⟨t,ct ▸ cos_arccos hx₁ hx₂,?_,?_,?_⟩
  · rw [ct]
    have e := sin_sq_add_cos_sq (arccos x)
    rw [cos_arccos hx₁ hx₂] at e
    have h := sin_nonneg_of_nonneg_of_le_pi at₀ at₁
    nlinarith
  · apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · dsimp [t]; linarith [pi_pos]
    · dsimp [t]; linarith
  · apply sin_nonneg_of_nonneg_of_le_pi <;> dsimp [t] <;> linarith [pi_pos]

theorem angle_lower_triangle {x y : ℝ} (circle : x^2+y^2=1) (hy : y≤0) :
    ∃ t : ℝ, cos (2*t)=x ∧ sin (2*t)=y ∧ 0≤cos t ∧ sin t≤0 := by
  obtain ⟨s,c,k,h,g⟩ := angle_upper_triangle (x:=x) (y:= -y) (by simpa using! circle) (by linarith)
  refine ⟨-s,?_,?_,by simpa using! h,by simpa using! g⟩ <;> simp [mul_neg, c,k]

theorem angle_upper_pentagon {x y : ℝ} (circle : x^2+y^2=1) (hy : 0≤y) :
    ∃ t : ℝ, cos (2*t)=x ∧ sin (2*t)=y ∧ cos t≤0 ∧ sin t≤0 := by
  obtain ⟨s,c,k,h,g⟩ := angle_upper_triangle circle hy
  refine ⟨s+π,?_,?_,by simpa using! h,by simpa using! g⟩ <;>
    simp [mul_add,cos_add_two_pi,sin_add_two_pi,c,k]

theorem angle_lower_pentagon {x y : ℝ} (circle : x^2+y^2=1) (hy : y≤0) :
    ∃ t : ℝ, cos (2*t)=x ∧ sin (2*t)=y ∧ cos t≤0 ∧ 0≤sin t := by
  obtain ⟨s,c,k,h,g⟩ := angle_lower_triangle circle hy
  refine ⟨s+π,?_,?_,by simpa using! h,by simpa using! g⟩ <;>
    simp [mul_add,cos_add_two_pi,sin_add_two_pi,c,k]

end Trefoil.Diagram.StandardMatch
