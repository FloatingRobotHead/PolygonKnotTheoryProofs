import TrexagonCompat
import RegularCylinder

namespace Trefoil.RegularResolution
open Set
open scoped Topology

noncomputable section

private theorem blend_inside (p P : ℂ) (hp : ‖p‖ < 1) (hP : ‖P‖ < 1)
    (t : Time) : ‖(1-t.val) • p + t.val • P‖ < 1 := by
  let m := max ‖p‖ ‖P‖
  have hm : m < 1 := max_lt hp hP
  apply lt_of_le_of_lt _ hm
  calc
    ‖(1-t.val) • p+t.val • P‖ ≤ ‖(1-t.val) • p‖+‖t.val • P‖ := norm_add_le ..
    _ = (1-t.val)*‖p‖+t.val*‖P‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.property.2),abs_of_nonneg t.property.1]
    _ ≤ (1-t.val)*m+t.val*m := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (le_max_right ..) t.property.1)
    _ = m := by ring

theorem same_side_attached_graphs
    (box : (ℝ × ℂ) ≃ₜ Space) (p q P Q : C(Time,ℂ))
    (exterior : Set Space) (outside : exterior ⊆ cylinderExterior box)
    (inside : ∀ z, ‖p z‖ < 1 ∧ ‖q z‖ < 1 ∧ ‖P z‖ < 1 ∧ ‖Q z‖ < 1)
    (separate : ∀ z, ∃ L : ℂ →ₗ[ℝ] ℝ,
      0 < L (q z-p z) ∧ 0 < L (Q z-P z))
    (ends : ∀ z, z=0 ∨ z=1 → p z=P z ∧ q z=Q z) :
    AmbientIsotopicFixing (cylinderExterior box)
      (exterior ∪ graphStrand box p ∪ graphStrand box q)
      (exterior ∪ graphStrand box P ∪ graphStrand box Q) := by
  let A : C(Time × Time,ℂ) :=
    ⟨fun v => (1-v.1.val) • p v.2+v.1.val • P v.2,by fun_prop⟩
  let B : C(Time × Time,ℂ) :=
    ⟨fun v => (1-v.1.val) • q v.2+v.1.val • Q v.2,by fun_prop⟩
  have bounded (v : Time × Time) : ‖A v‖<1 ∧ ‖B v‖<1 :=
    ⟨blend_inside _ _ (inside v.2).1 (inside v.2).2.2.1 v.1,
      blend_inside _ _ (inside v.2).2.1 (inside v.2).2.2.2 v.1⟩
  have apart (v : Time × Time) : A v ≠ B v := by
    obtain ⟨L,lp,lP⟩ := separate v.2
    have e : B v-A v = (1-v.1.val) • (q v.2-p v.2)+v.1.val • (Q v.2-P v.2) := by
      dsimp [A,B]
      ring
    have positive : 0 < L (B v-A v) := by
      rw [e,map_add,map_smul,map_smul]
      change 0 < (1-v.1.val)*L (q v.2-p v.2)+v.1.val*L (Q v.2-P v.2)
      by_cases zero : v.1.val=0
      · simpa [zero] using! lp
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr v.1.property.2) lp.le)
          (mul_pos (lt_of_le_of_ne v.1.property.1 (Ne.symm zero)) lP)
    intro eq
    rw [eq,sub_self,map_zero] at positive
    exact lt_irrefl _ positive
  obtain ⟨H,lev,st,marks,rim,fixed⟩ := Tangle.extend_two_strands A B bounded apart
  apply attached_graphs_of_motion box p q P Q exterior outside H lev st rim
  · intro t z w hz
    apply fixed z _ t w
    intro s
    obtain ⟨ep,eq⟩ := ends z hz
    constructor <;> simp [A,B,ep,eq,←add_smul] <;> ring
  · intro z
    simpa [A,B] using! marks 1 z

theorem same_side_knots
    (box : (ℝ × ℂ) ≃ₜ Space) (p q P Q : C(Time,ℂ))
    (exterior A B : Set Space) (outside : exterior ⊆ cylinderExterior box)
    (inside : ∀ z, ‖p z‖ < 1 ∧ ‖q z‖ < 1 ∧ ‖P z‖ < 1 ∧ ‖Q z‖ < 1)
    (separate : ∀ z, ∃ L : ℂ →ₗ[ℝ] ℝ,
      0 < L (q z-p z) ∧ 0 < L (Q z-P z))
    (ends : ∀ z, z=0 ∨ z=1 → p z=P z ∧ q z=Q z)
    (left : A=exterior ∪ graphStrand box p ∪ graphStrand box q)
    (right : B=exterior ∪ graphStrand box P ∪ graphStrand box Q) :
    AmbientIsotopicFixing (cylinderExterior box) A B := by
  rw [left,right]
  exact same_side_attached_graphs box p q P Q exterior outside inside separate ends

end
end Trefoil.RegularResolution
