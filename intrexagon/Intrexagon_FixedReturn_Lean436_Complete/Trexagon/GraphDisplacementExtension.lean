import TrexagonCompat
import GraphGermSeparation

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal ENNReal
noncomputable section

noncomputable def coordinateExtensionFactor : ℝ≥0 :=
  (Fintype.card (Fin 3) : ℝ≥0) ^ (1/(2:ℝ≥0∞)).toReal

theorem extend_parametrized_displacement {α : Type*}
    (f d : α → Space) {c : ℝ≥0}
    (bound : ∀a b,dist (d a) (d b)≤c*dist (f a) (f b)) :
    ∃D : Space → Space,LipschitzWith (coordinateExtensionFactor*c) D ∧
      ∀a,D (f a)=d a := by
  classical
  have agrees {a b : α} (same : f a=f b) : d a=d b := by
    apply dist_eq_zero.mp
    exact le_antisymm (by simpa [same] using! bound a b) dist_nonneg
  let g (x : Space) := if hx : x∈range f then d (Classical.choose hx) else 0
  have fit (a : α) : g (f a)=d a := by
    dsimp only [g]
    rw [dif_pos (show f a∈range f from ⟨a,rfl⟩)]
    exact agrees (Classical.choose_spec (show f a∈range f from ⟨a,rfl⟩))
  have gl : LipschitzOnWith c g (range f) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    simpa only [fit] using! bound a b
  let E := WithLp.equiv 2 (Fin 3 → ℝ)
  have leE : LipschitzWith 1 (E : Space → (Fin 3 → ℝ)) := PiLp.lipschitzWith_ofLp _ _
  obtain ⟨h,hl,eqh⟩ := (leE.comp_lipschitzOnWith gl).extend_pi
  have leI : LipschitzWith coordinateExtensionFactor (E.symm : (Fin 3 → ℝ) → Space) := by
    intro x y
    have H := (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin 3 => ℝ)) (E.symm x) (E.symm y)
    simpa [E,coordinateExtensionFactor] using! H
  refine ⟨fun x => E.symm (h x),by simpa only [one_mul] using! leI.comp hl,?_⟩
  intro a
  change E.symm (h (f a))=d a
  rw [←eqh (mem_range_self a),Function.comp_apply,E.symm_apply_apply,fit]

theorem small_parametrized_graph_motion {α : Type*}
    (f d : α → Space) {c : ℝ≥0}
    (bound : ∀a b,dist (d a) (d b)≤c*dist (f a) (f b))
    (small : coordinateExtensionFactor*c<1) :
    ∃H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time×Space => H z.1 z.2) ∧
      Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧
      (∀x,H 0 x=x) ∧
      ∀t a,H t (f a)=f a+(t:ℝ) • d a := by
  obtain ⟨D,dl,fit⟩ := extend_parametrized_displacement f d bound
  obtain ⟨H,cf,ci,form⟩ := small_displacement_motion small dl
  refine ⟨H,cf,ci,?_,?_⟩
  · intro x
    simp [form]
  · intro t a
    rw [form,fit]

end
end Trefoil.GraphMotion
