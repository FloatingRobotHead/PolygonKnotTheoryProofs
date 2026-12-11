module

public import KnotRemanence.FixedSourceGenericPath

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

def orderedParameterChamber (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {u | StrictMono u ∧ ∀ i, u i ∈ Ioo a b}

theorem orderedParameterChamber_open (n : ℕ) (a b : ℝ) :
    IsOpen (orderedParameterChamber n a b) := by
  have he : orderedParameterChamber n a b =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {u : Fin n → ℝ | u i < u j}) ∩
        {u : Fin n → ℝ | InParameterBox (fun _ => a) (fun _ => b) u} := by
    ext u
    simp only [orderedParameterChamber, mem_ofPred_eq, mem_inter_iff,
      mem_iInter, InParameterBox, StrictMono]
  rw [he]
  apply IsOpen.inter _ (isOpen_parameterBox _ _)
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_lt (continuous_apply i) (continuous_apply j)

theorem orderedParameterChamber_convex (n : ℕ) (a b : ℝ) :
    Convex ℝ (orderedParameterChamber n a b) := by
  intro u hu v hv c d hc hd hcd
  have hd1 : d ≤ 1 := by linarith
  have he : c • u + d • v = interpolateParameters u v d := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, interpolateParameters]
    have : c = 1-d := by linarith
    rw [this]
  rw [he]
  exact ⟨interpolateParameters_strictMono u v hu.1 hv.1 d ⟨hd,hd1⟩,
    fun i => interpolate_in_open_interval (hu.2 i) (hv.2 i) ⟨hd,hd1⟩⟩

/-- The generic motion theorem for cyclically ordered vertices lifted to a
single injective parameter interval of the source. Every vertex stays on the
same analytic curve, and its position in the cyclic order is preserved. -/
theorem ordered_fixed_source_motion {n : ℕ} (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hplane : ¬ Coplanar ℝ (range γ))
    (a b : ℝ) (hinj : Set.InjOn γ (Ioo a b))
    (hreg : ∀ t ∈ Ioo a b, sourceVelocity γ t ≠ 0)
    (u v : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hv : v ∈ orderedParameterChamber n a b)
    (huw : u ∉ coplanarityWalls γ n) (hvw : v ∉ coplanarityWalls γ n) :
    Nonempty (SourceMotion γ (orderedParameterChamber n a b) u v) := by
  apply exists_sourceMotion hn γ hγ hplane (orderedParameterChamber n a b)
    (orderedParameterChamber_open n a b) (orderedParameterChamber_convex n a b).isPreconnected
    ?_ ?_ u v hu hv huw hvw
  · intro x hx i j he
    exact hx.1.injective (hinj (hx.2 i) (hx.2 j) he)
  · exact fun x hx i => hreg (x i) (hx.2 i)

/-- The main result of chunk 3: an actual continuous parameter path between
prescribed generic ordered configurations, with finite ordinary event pieces.
No bad-set size, stratification, projected density, or path existence is assumed. -/
theorem ordered_fixed_source_generic_path {n : ℕ} (hn : 4 ≤ n) (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hplane : ¬ Coplanar ℝ (range γ))
    (a b : ℝ) (hinj : Set.InjOn γ (Ioo a b))
    (hreg : ∀ t ∈ Ioo a b, sourceVelocity γ t ≠ 0)
    (u v : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hv : v ∈ orderedParameterChamber n a b)
    (huw : u ∉ coplanarityWalls γ n) (hvw : v ∉ coplanarityWalls γ n) :
    ∃ p : Path u v,
      (∀ t, StrictMono (p t) ∧ (∀ i, p t i ∈ Ioo a b) ∧ p t ∉ badConfigurations γ n) ∧
      (pathWallTimes γ p).Finite ∧
      ∀ t (q r : Fin 4 → Fin n), Function.Injective q → Function.Injective r →
        configurationVolume γ q (p t) = 0 → configurationVolume γ r (p t) = 0 → range q = range r := by
  obtain ⟨p⟩ := ordered_fixed_source_motion hn γ hγ hplane a b hinj hreg u v hu hv huw hvw
  refine ⟨p.path, ?_, p.finite_wall_times hγ, ?_⟩
  · intro t
    exact ⟨(p.in_domain t).1, (p.in_domain t).2, p.avoids_bad hn t⟩
  · intro t q r hq hr hzq hzr
    exact off_bad_unique_geometric_wall γ _ (p.avoids_bad hn t) q r hq hr hzq hzr

end
end KnotRemanence
