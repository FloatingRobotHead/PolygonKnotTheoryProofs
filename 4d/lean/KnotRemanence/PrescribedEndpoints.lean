module

public import KnotRemanence.StaircaseEvents
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

theorem isOpen_parameterBox {n : ℕ} (lo hi : Fin n → ℝ) :
    IsOpen {x | InParameterBox lo hi x} := by
  have he : {x | InParameterBox lo hi x} =
      ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Ioo (lo i) (hi i) := by
    ext x
    simp [InParameterBox]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))

theorem path_trans_property {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (P : X → Prop)
    (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) : ∀ t, P ((p.trans q) t) := by
  intro t
  have h : (p.trans q) t ∈ range p ∪ range q := by
    rw [← Path.trans_range]
    exact mem_range_self t
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hp s
  · rw [← hs]; exact hq s

/-- In one parameter box, the existing anchor construction can be attached to
any prescribed wall-free endpoints. The connecting end segments are contained
in wall-free balls. The bad-set dimension bound remains an explicit input. -/
theorem prescribed_endpoint_path_in_box_of_dimension {n : ℕ}
    (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (lo hi u v : Fin n → ℝ)
    (hd : dimH (localizedBadConfigurations γ (Icc lo hi)) ≤ (n - 2 : ℕ))
    (hu : InParameterBox lo hi u) (hv : InParameterBox lo hi v)
    (huw : u ∉ coplanarityWalls γ n) (hvw : v ∉ coplanarityWalls γ n) :
    ∃ p : Path u v, ∀ t, InParameterBox lo hi (p t) ∧ p t ∉ badConfigurations γ n := by
  let V : Set (Fin n → ℝ) := {x | InParameterBox lo hi x} ∩ (coplanarityWalls γ n)ᶜ
  have hV : IsOpen V := (isOpen_parameterBox lo hi).inter
    (nonplanar_coplanarityWalls_closed_dense_compl γ hγ hplane n).1.isOpen_compl
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV u ⟨hu, huw⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV v ⟨hv, hvw⟩
  let U : Set ((Fin 2 × Fin n) → ℝ) :=
    {a | (fun i => a (0,i)) ∈ Metric.ball u ε ∧ (fun i => a (1,i)) ∈ Metric.ball v δ}
  have hU : IsOpen U := by
    have h0 : Continuous (fun a : (Fin 2 × Fin n) → ℝ => fun i => a (0,i)) := by fun_prop
    have h1 : Continuous (fun a : (Fin 2 × Fin n) → ℝ => fun i => a (1,i)) := by fun_prop
    exact (Metric.isOpen_ball.preimage h0).inter (Metric.isOpen_ball.preimage h1)
  have hne : U.Nonempty := by
    refine ⟨fun p => if p.1 = 0 then u p.2 else v p.2, ?_, ?_⟩
    · simpa using (Metric.mem_ball_self (x := u) hε)
    · simpa using (Metric.mem_ball_self (x := v) hδ)
  have hbox : ∀ a ∈ U, ∀ k, InParameterBox lo hi (fun i => a (k,i)) := by
    intro a ha k
    fin_cases k
    · exact (hεV ha.1).1
    · exact (hδV ha.2).1
  obtain ⟨a, ha, hc, hp⟩ := actual_bad_avoidance_in_box_of_dimension hn γ hγ hplane
    (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit => (1 : Fin 2)) lo hi hd U hU hne hbox
  let a0 : Fin n → ℝ := fun i => a (0,i)
  let a1 : Fin n → ℝ := fun i => a (1,i)
  have hb0 : ∀ t, Path.segment u a0 t ∈ V := by
    intro t
    apply hεV
    apply (convex_ball u ε).segment_subset (Metric.mem_ball_self hε) ha.1
    rw [← Path.range_segment]
    exact mem_range_self t
  have hb1 : ∀ t, Path.segment a1 v t ∈ V := by
    intro t
    apply hδV
    apply (convex_ball v δ).segment_subset ha.2 (Metric.mem_ball_self hδ)
    rw [← Path.range_segment]
    exact mem_range_self t
  let p := (Path.segment u a0).trans ((staircasePath 0 1 a).trans (Path.segment a1 v))
  refine ⟨p, ?_⟩
  dsimp only [p]
  apply path_trans_property _ _ (fun x => InParameterBox lo hi x ∧ x ∉ badConfigurations γ n)
  · intro t
    exact ⟨(hb0 t).1, fun h => (hb0 t).2 (badConfigurations_subset_walls γ hn h)⟩
  · apply path_trans_property _ _ (fun x => InParameterBox lo hi x ∧ x ∉ badConfigurations γ n)
    · exact hp ()
    · intro t
      exact ⟨(hb1 t).1, fun h => (hb1 t).2 (badConfigurations_subset_walls γ hn h)⟩

end
end KnotRemanence
