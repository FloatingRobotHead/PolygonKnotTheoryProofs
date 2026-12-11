import TrexagonCompat
import TrexagonDirectSamplingCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Trefoil.DirectSampling
noncomputable section
set_option maxHeartbeats 8000000

def affineRow (p : Fin 3 → ℝ) : Row := ![1,p 0,p 1,p 2]

def weight (σ : ℝ) (P : Samples) (j : Minor) : ℝ := σ * signedMinor P j

@[simp] theorem affineRow_succ (p : Fin 3 → ℝ) (j : Fin 3) : affineRow p j.succ = p j := by
  fin_cases j <;> rfl

theorem cramer (a r f b x : Row) (j : Fin 4) :
    det4 a r f b * x j =
      det4 x r f b * a j + det4 a x f b * r j +
      det4 a r x b * f j + det4 a r f x * b j := by
  have h0 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h0 j with rfl | rfl | rfl | rfl <;> unfold det4 longitudinal transverse <;> ring

theorem weight_cross (σ : ℝ) (P : Samples) :
    weight σ P .early₁ * weight σ P .late₂ - weight σ P .early₂ * weight σ P .late₁ =
      weight σ P .frame * weight σ P .cross := by
  simp only [weight, signedMinor, det4, longitudinal, transverse]
  ring

theorem weight_height (σ : ℝ) (P : Samples) :
    weight σ P .early₃ * weight σ P .late₄ - weight σ P .early₄ * weight σ P .late₃ =
      weight σ P .frame * weight σ P .height := by
  simp only [weight, signedMinor, det4, longitudinal, transverse]
  ring

theorem weight_early (σ : ℝ) (P : Samples) (j : Fin 4) :
    weight σ P .frame * P 2 j =
      -weight σ P .early₁ * P 1 j + weight σ P .early₂ * P 4 j +
      weight σ P .early₃ * P 5 j + weight σ P .early₄ * P 0 j := by
  simp only [weight, signedMinor]
  linear_combination σ * cramer (P 1) (P 4) (P 5) (P 0) (P 2) j

theorem weight_late (σ : ℝ) (P : Samples) (j : Fin 4) :
    weight σ P .frame * P 3 j =
      weight σ P .late₁ * P 1 j - weight σ P .late₂ * P 4 j +
      weight σ P .late₃ * P 5 j + weight σ P .late₄ * P 0 j := by
  simp only [weight, signedMinor]
  linear_combination σ * cramer (P 1) (P 4) (P 5) (P 0) (P 3) j

end
end Trefoil.DirectSampling
