import TrexagonCompat
import Trefoil.Ambient
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Trefoil.Handcuff
open Set
open scoped NNReal
noncomputable section

theorem extend_graph_displacement {α : Type*} (f g : α → Space) {c : ℝ≥0}
    (small : ∀ p q, dist (g p-f p) (g q-f q) ≤ (c:ℝ)*dist (f p) (f q)) :
    ∃ D : Space → Space,
      LipschitzWith (lipschitzExtensionConstant Space*c) D ∧
      ∀ p, D (f p)=g p-f p := by
  classical
  let d (x : Space) : Space := if h : x∈range f then
    g h.choose-f h.choose else 0
  have on_graph (p : α) : d (f p)=g p-f p := by
    dsimp only [d]
    rw [dif_pos (mem_range_self p)]
    have eq := (mem_range_self p : f p∈range f).choose_spec
    have est := small (mem_range_self p : f p∈range f).choose p
    rw [eq,dist_self,mul_zero] at est
    simpa only [eq] using! dist_le_zero.mp est
  have lip : LipschitzOnWith c d (range f) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    simpa only [on_graph] using! small p q
  obtain ⟨D,lipD,matchD⟩ := lip.extend_finite_dimension
  exact ⟨D,lipD,fun p => (matchD (mem_range_self p)).symm.trans (on_graph p)⟩

theorem small_graph_displacement {α : Type*} (f : α → Space) :
    ∃ ε>0, ∀ g : α → Space,
      (∀ p q, dist (g p-f p) (g q-f q) ≤ ε*dist (f p) (f q)) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ ∀ p, H 1 (f p)=g p := by
  let C := lipschitzExtensionConstant Space
  let ε : ℝ≥0 := (2*(C+1))⁻¹
  have ep : 0<ε := by dsimp [ε]; positivity
  have small : C*ε<1 := by
    apply NNReal.coe_lt_coe.mp
    change (C:ℝ)*(2*((C:ℝ)+1))⁻¹<1
    rw [←div_eq_mul_inv,div_lt_iff₀ (by positivity : 0<2*((C:ℝ)+1))]
    linarith [show (0:ℝ)≤C from C.property]
  refine ⟨ε,ep,?_⟩
  intro g bound
  obtain ⟨D,lip,on_graph⟩ := extend_graph_displacement f g bound
  obtain ⟨H,forward,backward,motion⟩ := small_displacement_motion small lip
  refine ⟨H,forward,backward,?_,?_⟩
  · intro x; simp [motion]
  · intro p; simp [motion,on_graph]

theorem small_graph_displacement_fixing {α : Type*} (f : α → Space)
    (fixed : Set Space) :
    ∃ ε>0, ∀ g : α → Space,
      (∀ p q, dist (g p-f p) (g q-f q) ≤ ε*dist (f p) (f q)) →
      (∀ p x, x∈fixed → ‖g p-f p‖ ≤ ε*dist (f p) x) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ t x, x∈fixed → H t x=x) ∧
        ∀ p, H 1 (f p)=g p := by
  let C := lipschitzExtensionConstant Space
  let ε : ℝ≥0 := (2*(C+1))⁻¹
  have ep : 0<ε := by dsimp [ε]; positivity
  have sml : C*ε<1 := by
    apply NNReal.coe_lt_coe.mp
    change (C:ℝ)*(2*((C:ℝ)+1))⁻¹<1
    rw [←div_eq_mul_inv,div_lt_iff₀ (by positivity : 0<2*((C:ℝ)+1))]
    linarith [show (0:ℝ)≤C from C.property]
  refine ⟨ε,ep,?_⟩
  intro g graph away
  let F : α ⊕ fixed → Space := Sum.elim f Subtype.val
  let G : α ⊕ fixed → Space := Sum.elim g Subtype.val
  have bound (p q : α ⊕ fixed) :
      dist (G p-F p) (G q-F q) ≤ (ε:ℝ)*dist (F p) (F q) := by
    rcases p with p|p <;> rcases q with q|q
    · exact graph p q
    · simpa [F,G] using! away p q q.property
    · simpa [F,G,dist_comm] using! away q p p.property
    · simpa [F,G] using! (mul_nonneg ε.property (dist_nonneg (x:=(p:Space)) (y:=(q:Space))))
  obtain ⟨D,lip,on_graph⟩ := extend_graph_displacement F G bound
  obtain ⟨H,forward,backward,motion⟩ := small_displacement_motion sml lip
  refine ⟨H,forward,backward,?_,?_,?_⟩
  · intro x; simp [motion]
  · intro t x hx
    have z := on_graph (Sum.inr ⟨x,hx⟩)
    simp only [F,G,Sum.elim_inr,sub_self] at z
    simp [motion,z]
  · intro p
    have z := on_graph (Sum.inl p)
    simpa [motion,F,G] using! congrArg (fun y : Space => f p+y) z

end
end Trefoil.Handcuff
