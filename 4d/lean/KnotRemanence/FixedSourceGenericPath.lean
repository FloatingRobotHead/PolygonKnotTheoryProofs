module

public import KnotRemanence.SourceMotion

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

theorem parameterBox_subset_closed {n : ℕ} (lo hi : Fin n → ℝ) :
    {x | InParameterBox lo hi x} ⊆ Icc lo hi :=
  fun _ h => ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩

theorem sourceMotion_in_box {n : ℕ}
    (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (D : Set (Fin n → ℝ))
    (hiD : ∀ u ∈ D, Function.Injective (fun i => γ (u i)))
    (hvD : ∀ u ∈ D, ∀ i, sourceVelocity γ (u i) ≠ 0)
    (lo hi u v : Fin n → ℝ) (hboxD : Icc lo hi ⊆ D)
    (hu : InParameterBox lo hi u) (hv : InParameterBox lo hi v)
    (huw : u ∉ coplanarityWalls γ n) (hvw : v ∉ coplanarityWalls γ n) :
    Nonempty (SourceMotion γ D u v) := by
  have hd := localized_badConfigurations_dimH_le γ hγ hplane (Icc lo hi)
    (fun u hu => hiD u (hboxD hu)) (fun u hu => hvD u (hboxD hu))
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
  let p0 : SourceMotion γ D u a0 := .wallFree (Path.segment u a0)
    (fun t => hboxD (parameterBox_subset_closed lo hi (hb0 t).1)) (fun t => (hb0 t).2)
  let p1 : SourceMotion γ D a0 a1 := .staircase 0 1 a
    (fun t => hboxD (parameterBox_subset_closed lo hi (hp () t).1))
    (fun t => (hp () t).2) (hc ())
  let p2 : SourceMotion γ D a1 v := .wallFree (Path.segment a1 v)
    (fun t => hboxD (parameterBox_subset_closed lo hi (hb1 t).1)) (fun t => (hb1 t).2)
  exact ⟨p0.trans (p1.trans p2)⟩

/-- Prescribed wall-free configurations in any connected open region of distinct
regular source points have a finite certified motion on that exact source.
The bad-set dimension and generic-anchor facts are proved, not hypotheses. -/
theorem exists_sourceMotion {n : ℕ} (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hplane : ¬ Coplanar ℝ (range γ))
    (D : Set (Fin n → ℝ)) (ho : IsOpen D) (hc : IsPreconnected D)
    (hiD : ∀ u ∈ D, Function.Injective (fun i => γ (u i)))
    (hvD : ∀ u ∈ D, ∀ i, sourceVelocity γ (u i) ≠ 0)
    (u v : Fin n → ℝ) (hu : u ∈ D) (hv : v ∈ D)
    (huw : u ∉ coplanarityWalls γ n) (hvw : v ∉ coplanarityWalls γ n) :
    Nonempty (SourceMotion γ D u v) := by
  apply connected_dense_local_relation D (coplanarityWalls γ n)ᶜ hc
    (nonplanar_coplanarityWalls_closed_dense_compl γ hγ hplane n).2
    (fun u v => Nonempty (SourceMotion γ D u v))
    (fun ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩) ?_ u v hu hv huw hvw
  intro x hx
  obtain ⟨lo,hi,hxbox,hboxD⟩ := open_contains_closed_parameterBox D ho x hx
  refine ⟨{x | InParameterBox lo hi x}, isOpen_parameterBox lo hi, hxbox,
    (parameterBox_subset_closed lo hi).trans hboxD, ?_⟩
  intro a ha haw b hb hbw
  exact sourceMotion_in_box hn γ hγ hplane D hiD hvD lo hi a b hboxD ha hb haw hbw

/-- An actual continuous path, with prescribed endpoints, a finite set of wall
events, and no collinear, simultaneous, or tangential bad configurations. -/
theorem fixed_source_generic_path {n : ℕ} (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hplane : ¬ Coplanar ℝ (range γ))
    (D : Set (Fin n → ℝ)) (ho : IsOpen D) (hc : IsPreconnected D)
    (hiD : ∀ u ∈ D, Function.Injective (fun i => γ (u i)))
    (hvD : ∀ u ∈ D, ∀ i, sourceVelocity γ (u i) ≠ 0)
    (u v : Fin n → ℝ) (hu : u ∈ D) (hv : v ∈ D)
    (huw : u ∉ coplanarityWalls γ n) (hvw : v ∉ coplanarityWalls γ n) :
    ∃ p : Path u v, (∀ t, p t ∈ D ∧ p t ∉ badConfigurations γ n) ∧
      (pathWallTimes γ p).Finite := by
  obtain ⟨p⟩ := exists_sourceMotion hn γ hγ hplane D ho hc hiD hvD u v hu hv huw hvw
  exact ⟨p.path, fun t => ⟨p.in_domain t, p.avoids_bad hn t⟩, p.finite_wall_times hγ⟩

end
end KnotRemanence
