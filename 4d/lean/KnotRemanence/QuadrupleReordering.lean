module

public import KnotRemanence.EventsOutsideBad
public import KnotRemanence.DoubleEvents
public import KnotRemanence.TangentIncidenceDimension

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

def swapLast {n : ℕ} (q : Fin 4 → Fin n) (i : Fin 4) : Fin 4 → Fin n :=
  q ∘ Equiv.swap i 3

theorem swapLast_injective {n : ℕ} (q : Fin 4 → Fin n) (hq : Function.Injective q) (i : Fin 4) :
    Function.Injective (swapLast q i) := hq.comp (Equiv.swap i 3).injective

theorem swapLast_last {n : ℕ} (q : Fin 4 → Fin n) (i : Fin 4) : swapLast q i 3 = q i := by
  simp [swapLast]

theorem swapLast_range {n : ℕ} (q : Fin 4 → Fin n) (i : Fin 4) : range (swapLast q i) = range q := by
  exact (Equiv.swap i 3).surjective.range_comp q

theorem configurationVolume_swapLast {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (i : Fin 4) (u : Fin n → ℝ) :
    configurationVolume γ (swapLast q i) u =
      if i = 3 then configurationVolume γ q u else -configurationVolume γ q u := by
  fin_cases i <;> simp [configurationVolume, swapLast, Equiv.swap_apply_def, scalarTriple,
    Pi.sub_apply] <;> ring

theorem configurationVolume_swapLast_zero_iff {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (i : Fin 4) (u : Fin n → ℝ) :
    configurationVolume γ (swapLast q i) u = 0 ↔ configurationVolume γ q u = 0 := by
  rw [configurationVolume_swapLast]
  split_ifs <;> simp

theorem coordinateVolumeDerivative_swapLast_zero {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (i : Fin 4) (u : Fin n → ℝ)
    (h : coordinateVolumeDerivative γ q (q i) u = 0) :
    coordinateVolumeDerivative γ (swapLast q i) (swapLast q i 3) u = 0 := by
  rw [swapLast_last]
  by_cases hi : i = 3
  · have he : configurationVolume γ (swapLast q i) = configurationVolume γ q := by
      ext v
      simp [configurationVolume_swapLast, hi]
    simpa only [coordinateVolumeDerivative, he] using h
  · have he : configurationVolume γ (swapLast q i) = -configurationVolume γ q := by
      ext v
      simp [configurationVolume_swapLast, hi]
    simpa only [coordinateVolumeDerivative, he, fderiv_neg, neg_apply, neg_eq_zero] using h

theorem last_coordinateVolumeDerivative {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (u : Fin n → ℝ) :
    coordinateVolumeDerivative γ q (q 3) u =
      scalarTriple (γ (u (q 1)) - γ (u (q 0))) (γ (u (q 2)) - γ (u (q 0)))
        (sourceVelocity γ (u (q 3))) := by
  have hd := coordinateVolumeDerivative_hasDerivAt γ hγ q (q 3) u (u (q 3))
  simp only [Function.update_eq_self] at hd
  have he : (fun t => configurationVolume γ q (Function.update u (q 3) t)) =
      fun t => scalarTriple (γ (u (q 1)) - γ (u (q 0)))
        (γ (u (q 2)) - γ (u (q 0))) (γ t - γ (u (q 0))) := by
    ext t
    exact configurationVolume_update_last γ q hq u t
  rw [he] at hd
  exact hd.unique (one_vertex_volume_derivative γ _ _ _ _ _
    (fun i => (hγ i _).differentiableAt.hasDerivAt))

theorem normalValue_cross_eq_scalarTriple (a b v : Fin 3 → ℝ) :
    normalValue (crossProduct a b) v = scalarTriple a b v := by
  simp [normalValue, cross_apply, scalarTriple]
  ring

theorem normalValue_cross_companions (A B C : Fin 3 → ℝ) :
    normalValue (crossProduct (B-A) (C-A)) B = normalValue (crossProduct (B-A) (C-A)) A ∧
    normalValue (crossProduct (B-A) (C-A)) C = normalValue (crossProduct (B-A) (C-A)) A := by
  constructor <;> simp [normalValue, cross_apply, Pi.sub_apply] <;> ring

end
end KnotRemanence
