module

public import KnotRemanence.PlaneSections
public import KnotRemanence.LocalCrossings

/-! Explicit one-parameter charts for the planes through a nonzero tangent.
These algebraic charts and their finite companion fibers are inputs to, not a
replacement for, the still missing geometric dimension/projection theorem. -/

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

def tangentNormalChart (v : Fin 3 → ℝ) (a b c : Fin 3) (r : ℝ) : Fin 3 → ℝ :=
  Function.update (Function.update (Function.update 0 a 1) b r) c (-(v a + r * v b) / v c)

theorem tangentNormalChart_nonzero (v : Fin 3 → ℝ) (a b c : Fin 3) (r : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) : tangentNormalChart v a b c r ≠ 0 := by
  intro h
  have he := congrFun h a
  simp [tangentNormalChart, Function.update_of_ne hab, Function.update_of_ne hac] at he

theorem tangentNormalChart_perpendicular (v : Fin 3 → ℝ) (a b c : Fin 3) (r : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : v c ≠ 0) :
    normalValue (tangentNormalChart v a b c r) v = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [normalValue, tangentNormalChart]
  ring

theorem exists_normal_velocity_pivots (N v : Fin 3 → ℝ) (hN : N ≠ 0) (hv : v ≠ 0)
    (hperp : normalValue N v = 0) : ∃ a c, a ≠ c ∧ N a ≠ 0 ∧ v c ≠ 0 := by
  have hex : ∃ a, N a ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (funext h)
  obtain ⟨a, ha⟩ := hex
  have hex' : ∃ c, a ≠ c ∧ v c ≠ 0 := by
    by_contra h
    have ho (c : Fin 3) (hc : a ≠ c) : v c = 0 := by
      by_contra hn
      exact h ⟨c, hc, hn⟩
    have he : normalValue N v = N a * v a := by
      fin_cases a <;> simp_all [normalValue]
    have hz : v a = 0 := (mul_eq_zero.mp (he.symm.trans hperp)).resolve_left ha
    apply hv
    funext c
    by_cases hc : a = c
    · simpa [← hc] using hz
    · exact ho c hc
  obtain ⟨c, hac, hc⟩ := hex'
  exact ⟨a, c, hac, ha, hc⟩

theorem fin_three_remaining_index (a c : Fin 3) (hac : a ≠ c) :
    ∃ b : Fin 3, a ≠ b ∧ b ≠ c := by
  fin_cases a <;> fin_cases c <;> simp_all
  all_goals first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
    exact ⟨2, by decide, by decide⟩

theorem tangentNormalChart_representation (N v : Fin 3 → ℝ) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hNa : N a ≠ 0) (hvc : v c ≠ 0)
    (hperp : normalValue N v = 0) :
    N = N a • tangentNormalChart v a b c (N b / N a) := by
  funext j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all only [ne_eq, not_true_eq_false]
  all_goals fin_cases j <;> simp [tangentNormalChart, Pi.smul_apply, smul_eq_mul]
  all_goals simp_all [normalValue]
  all_goals field_simp [hNa, hvc]
  all_goals nlinarith

/-- Every nonzero normal perpendicular to a nonzero tangent is a nonzero scalar
multiple of one of finitely many one-real-parameter normal charts. -/
theorem tangent_plane_chart_cover (N v : Fin 3 → ℝ) (hN : N ≠ 0) (hv : v ≠ 0)
    (hperp : normalValue N v = 0) :
    ∃ (a b c : Fin 3) (r scale : ℝ),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v c ≠ 0 ∧ scale ≠ 0 ∧
        N = scale • tangentNormalChart v a b c r := by
  obtain ⟨a, c, hac, ha, hc⟩ := exists_normal_velocity_pivots N v hN hv hperp
  obtain ⟨b, hab, hbc⟩ := fin_three_remaining_index a c hac
  exact ⟨a, b, c, N b / N a, N a, hab, hac, hbc, hc, ha,
    tangentNormalChart_representation N v a b c hab hac hbc ha hc hperp⟩

theorem planeEquation_scaled_through_point (γ : ℝ → Fin 3 → ℝ)
    (N A : Fin 3 → ℝ) (scale t : ℝ) :
    planeEquation γ (scale • N) (normalValue (scale • N) A) t =
      scale * planeEquation γ N (normalValue N A) t := by
  simp only [planeEquation, normalValue, Pi.smul_apply, smul_eq_mul]
  ring

theorem planeEquation_scaled_zero_iff (γ : ℝ → Fin 3 → ℝ)
    (N A : Fin 3 → ℝ) (scale t : ℝ) (hs : scale ≠ 0) :
    planeEquation γ (scale • N) (normalValue (scale • N) A) t = 0 ↔
      planeEquation γ N (normalValue N A) t = 0 := by
  rw [planeEquation_scaled_through_point]
  simp [hs]

theorem scalarTriple_eq_normalValue (u v w : Fin 3 → ℝ) :
    scalarTriple u v w = normalValue (crossProduct u v) w := by
  simp [scalarTriple, normalValue, cross_apply]
  ring

/-- An actual coplanarity event with zero derivative in the moving source
parameter has its plane normal in the explicit chart cover. This derives
perpendicularity from the geometric volume derivative, rather than assuming it. -/
theorem critical_volume_event_chart (γ : ℝ → Fin 3 → ℝ)
    (A B C v : Fin 3 → ℝ) (t : ℝ) (hi : AffineIndependent ℝ ![A, B, C]) (hv : v ≠ 0)
    (hd : ∀ i, HasDerivAt (fun s => γ s i) (v i) t)
    (hz : scalarTriple (B - A) (C - A) (γ t - A) = 0)
    (hc : deriv (fun s => scalarTriple (B - A) (C - A) (γ s - A)) t = 0) :
    planeEquation γ (crossProduct (B - A) (C - A))
      (normalValue (crossProduct (B - A) (C - A)) A) t = 0 ∧
    ∃ (a b c : Fin 3) (r scale : ℝ),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v c ≠ 0 ∧ scale ≠ 0 ∧
        crossProduct (B - A) (C - A) = scale • tangentNormalChart v a b c r := by
  refine ⟨(scalarTriple_eq_planeEquation γ A B C t).symm.trans hz, ?_⟩
  apply tangent_plane_chart_cover _ v (independent_triple_normal_ne_zero A B C hi) hv
  rw [← scalarTriple_eq_normalValue, ← (one_vertex_volume_derivative γ A B C v t hd).deriv]
  exact hc

/-- A chart specifies a proper plane through the source point. Its companion
tuples on compact parameter sets form a finite fiber. -/
theorem finite_tangent_chart_companions {I : Type*} [Fintype I]
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) (t : ℝ) (v : Fin 3 → ℝ) (a b c : Fin 3) (r : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (K : I → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    {u : I → ℝ | ∀ i, u i ∈ K i ∧
      planeEquation γ (tangentNormalChart v a b c r)
        (normalValue (tangentNormalChart v a b c r) (γ t)) (u i) = 0}.Finite :=
  finite_plane_companion_tuples γ hγ hn _ (tangentNormalChart_nonzero v a b c r hab hac) _ K hK

end
end KnotRemanence
