module

public import KnotRemanence.BadConfigurations
public import KnotRemanence.LocalCrossings
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Concrete consequences of avoiding the geometric bad set.
In particular, the partial derivative used in its definition is proved to be
the derivative of the actual one-coordinate source motion. -/

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

theorem coordinateVolumeDerivative_hasDerivAt {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (q : Fin 4 → Fin n) (j : Fin n) (u : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun t => configurationVolume γ q (Function.update u j t))
      (coordinateVolumeDerivative γ q j (Function.update u j s)) s :=
  (((analytic_configurationVolume γ hγ q) _ (mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt
    s (hasDerivAt_update u j s)

theorem off_bad_triple_normal_ne_zero {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (u : Fin n → ℝ)
    (hu : u ∉ badConfigurations γ n) (q : Fin 3 → Fin n) (hq : Function.Injective q) :
    tripleNormal γ q u ≠ 0 := by
  intro hz
  exact hu (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨q, hq⟩, hz⟩)))

/-- At a wall event outside B, any other vanishing quadruple has exactly the
same four indices. Permutations do not count as extra geometric events. -/
theorem off_bad_unique_geometric_wall {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (u : Fin n → ℝ)
    (hu : u ∉ badConfigurations γ n) (q r : Fin 4 → Fin n)
    (hq : Function.Injective q) (hr : Function.Injective r)
    (hzq : configurationVolume γ q u = 0) (hzr : configurationVolume γ r u = 0) :
    range q = range r := by
  by_contra hne
  exact hu (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨(⟨q, hq⟩, ⟨r, hr⟩), hne⟩, hzq, hzr⟩)))

theorem off_bad_coordinate_derivative_ne_zero {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (u : Fin n → ℝ) (hu : u ∉ badConfigurations γ n)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin n) (hj : j ∈ range q)
    (hz : configurationVolume γ q u = 0) : coordinateVolumeDerivative γ q j u ≠ 0 := by
  intro hc
  exact hu (Or.inr (mem_iUnion.mpr ⟨⟨q, hq⟩, mem_iUnion.mpr ⟨⟨j, hj⟩, hz, hc⟩⟩))

/-- A participating coordinate moving through a coplanarity event outside B
crosses its wall with nonzero derivative, opposite normalized signs, and a
unique nearby zero. This is an actual source-coordinate motion. -/
theorem off_bad_coordinate_crossing {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (u : Fin n → ℝ)
    (hu : u ∉ badConfigurations γ n) (q : Fin 4 → Fin n) (hq : Function.Injective q)
    (j : Fin n) (hj : j ∈ range q) (hz : configurationVolume γ q u = 0) :
    ∀ᶠ t in 𝓝 (u j),
      (u j < t → 0 < coordinateVolumeDerivative γ q j u *
        configurationVolume γ q (Function.update u j t)) ∧
      (t < u j → coordinateVolumeDerivative γ q j u *
        configurationVolume γ q (Function.update u j t) < 0) ∧
      (configurationVolume γ q (Function.update u j t) = 0 ↔ t = u j) := by
  have hd := coordinateVolumeDerivative_hasDerivAt γ hγ q j u (u j)
  simp only [Function.update_eq_self] at hd
  apply nonzero_derivative_crossing hd (off_bad_coordinate_derivative_ne_zero γ u hu q hq j hj hz)
  simpa only [Function.update_eq_self] using hz

end
end KnotRemanence
