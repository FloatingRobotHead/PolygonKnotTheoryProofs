module

public import KnotRemanence.PlaneSections

/-! Finite fibers for simultaneous coplanarity of two actual quadruples.
Each quadruple is numbered with its exclusive moving index last. Proving the
dimension and projected-density consequences is a separate obligation. -/

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

theorem configurationVolume_update_outside {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (u : Fin n → ℝ) (j : Fin n) (hj : ∀ k, q k ≠ j) (t : ℝ) :
    configurationVolume γ q (Function.update u j t) = configurationVolume γ q u := by
  simp only [configurationVolume, Function.update_of_ne (hj 0), Function.update_of_ne (hj 1),
    Function.update_of_ne (hj 2), Function.update_of_ne (hj 3)]

theorem configurationVolume_update_last {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (u : Fin n → ℝ) (t : ℝ) :
    configurationVolume γ q (Function.update u (q 3) t) =
      scalarTriple (γ (u (q 1)) - γ (u (q 0))) (γ (u (q 2)) - γ (u (q 0)))
        (γ t - γ (u (q 0))) := by
  simp only [configurationVolume, Function.update_self,
    Function.update_of_ne (hq.ne (show (0 : Fin 4) ≠ 3 by decide)),
    Function.update_of_ne (hq.ne (show (1 : Fin 4) ≠ 3 by decide)),
    Function.update_of_ne (hq.ne (show (2 : Fin 4) ≠ 3 by decide))]

def twoParameterConfiguration {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) (p : ℝ × ℝ) : Fin n → ℝ :=
  Function.update (Function.update u i p.1) j p.2

theorem twoParameterConfiguration_volumes {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q r : Fin 4 → Fin n) (hq : Function.Injective q) (hr : Function.Injective r)
    (hqr : ∀ k, q k ≠ r 3) (hrq : ∀ k, r k ≠ q 3) (u : Fin n → ℝ) (p : ℝ × ℝ) :
    configurationVolume γ q (twoParameterConfiguration u (q 3) (r 3) p) =
      scalarTriple (γ (u (q 1)) - γ (u (q 0))) (γ (u (q 2)) - γ (u (q 0)))
        (γ p.1 - γ (u (q 0))) ∧
    configurationVolume γ r (twoParameterConfiguration u (q 3) (r 3) p) =
      scalarTriple (γ (u (r 1)) - γ (u (r 0))) (γ (u (r 2)) - γ (u (r 0)))
        (γ p.2 - γ (u (r 0))) := by
  unfold twoParameterConfiguration
  constructor
  · rw [configurationVolume_update_outside γ q _ _ hqr, configurationVolume_update_last γ q hq]
  · rw [Function.update_comm (hqr 3), configurationVolume_update_outside γ r _ _ hrq,
      configurationVolume_update_last γ r hr]

/-- With all other coordinates fixed, two distinct walls have a finite fiber in
one exclusive parameter from each wall, provided their stationary triples are
independent. This is the concrete finite-fiber input for the double-wall locus. -/
theorem finite_simultaneous_coplanarity_fiber {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (q r : Fin 4 → Fin n) (hq : Function.Injective q) (hr : Function.Injective r)
    (hqr : ∀ k, q k ≠ r 3) (hrq : ∀ k, r k ≠ q 3) (u : Fin n → ℝ)
    (hi : AffineIndependent ℝ ![γ (u (q 0)), γ (u (q 1)), γ (u (q 2))])
    (hj : AffineIndependent ℝ ![γ (u (r 0)), γ (u (r 1)), γ (u (r 2))])
    (K₁ K₂ : Set ℝ) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    {p : ℝ × ℝ | p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧
      configurationVolume γ q (twoParameterConfiguration u (q 3) (r 3) p) = 0 ∧
      configurationVolume γ r (twoParameterConfiguration u (q 3) (r 3) p) = 0}.Finite := by
  apply ((finite_coplanarity_parameters γ hγ hn _ _ _ hi K₁ hK₁).prod
    (finite_coplanarity_parameters γ hγ hn _ _ _ hj K₂ hK₂)).subset
  intro p hp
  have hv := twoParameterConfiguration_volumes γ q r hq hr hqr hrq u p
  exact ⟨⟨hp.1, hv.1 ▸ hp.2.2.1⟩, ⟨hp.2.1, hv.2 ▸ hp.2.2.2⟩⟩

end
end KnotRemanence
