import TrexagonCompat
import NondevelopableWallFaces

namespace Trefoil.Nondevelopable
open Set GraphMetric CylinderGluing
noncomputable section

theorem retained_interval_incidence {A B x y : ℝ} (order : A<B)
    (separate : B≤x ∨ y≤A) (s : Time)
    (inside : A+(s:ℝ)*(B-A)∈Icc x y) :
    (s=0 ∧ A+(s:ℝ)*(B-A)=y) ∨
    (s=1 ∧ A+(s:ℝ)*(B-A)=x) := by
  have lower : A≤A+(s:ℝ)*(B-A) := by
    nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr order.le)]
  have upper : A+(s:ℝ)*(B-A)≤B := by
    nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr order.le)]
  rcases separate with before | after
  · have endpoint : A+(s:ℝ)*(B-A)=x := le_antisymm (upper.trans before) inside.1
    have parameter : (s:ℝ)=1 := by
      have at_end : A+(s:ℝ)*(B-A)=B := by linarith [inside.1]
      have product : ((s:ℝ)-1)*(B-A)=0 := by nlinarith
      have first := (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr order.ne')
      linarith
    exact Or.inr ⟨Subtype.ext parameter,endpoint⟩
  · have endpoint : A+(s:ℝ)*(B-A)=y := le_antisymm inside.2 (after.trans lower)
    have parameter : (s:ℝ)=0 := by
      have at_start : A+(s:ℝ)*(B-A)=A := by linarith [inside.2]
      have product : (s:ℝ)*(B-A)=0 := by linarith
      exact (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr order.ne')
    exact Or.inl ⟨Subtype.ext parameter,endpoint⟩

theorem retained_graph_face_incidence (f : ℝ → Space) (height : Space → ℝ)
    (C : Set Space) {A B x y : ℝ} (order : A<B)
    (separate : B≤x ∨ y≤A)
    (exhaust : ∀ u∈Icc A B, f u∈C → u∈Icc x y)
    (lower_face : height (f x)=0) (upper_face : height (f y)=1)
    (s : Time) (inside : f (A+(s:ℝ)*(B-A))∈C) :
    (s=0 ∧ height (f (A+(s:ℝ)*(B-A)))=1) ∨
    (s=1 ∧ height (f (A+(s:ℝ)*(B-A)))=0) := by
  have parameter : A+(s:ℝ)*(B-A)∈Icc A B := by
    constructor
    · nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr order.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr order.le)]
  rcases retained_interval_incidence order separate s (exhaust _ parameter inside) with
    ⟨at_zero,at_upper⟩ | ⟨at_one,at_lower⟩
  · exact Or.inl ⟨at_zero,by rw [at_upper,upper_face]⟩
  · exact Or.inr ⟨at_one,by rw [at_lower,lower_face]⟩

namespace RulingFrame
variable {K : AnalyticKnot} {a d : ℝ} (F : RulingFrame K a d)

theorem longitudinal_return (m q : ℝ) :
    F.longitudinal m (GraphMetric.returnEdge K (a,d) q)=
      F.longitudinal m (K.curve a)+q := by
  change F.longitudinal m (K.curve a+q • (K.curve d-K.curve a))=_
  rw [map_add,map_smul,F.longitudinal_axis,smul_eq_mul,mul_one]

theorem comparison_return_height (m p r l e : ℝ)
    (rn : r≠0) (ln : l≠0) (en : e≠0) (q : ℝ) :
    (F.comparisonChart m p r l e rn ln en (GraphMetric.returnEdge K (a,d) q)).1=
      ((q-p)/r+1)/2 := by
  have station := F.comparison_longitudinal m p r l e rn ln en
    (GraphMetric.returnEdge K (a,d) q)
  rw [F.longitudinal_return] at station
  field_simp
  nlinarith

theorem comparison_return_parameter (m p r l e : ℝ)
    (positive : 0<r) (ln : l≠0) (en : e≠0) {q : ℝ}
    (inside : GraphMetric.returnEdge K (a,d) q∈closedCylinder
      (F.comparisonChart m p r l e positive.ne' ln en).symm 0 1) :
    q∈Icc (p-r) (p+r) := by
  have slab := F.comparison_cylinder_slab m p r l e positive ln en inside
  rw [F.longitudinal_return] at slab
  constructor <;> linarith [slab.1,slab.2]

end RulingFrame
end
end Trefoil.Nondevelopable
