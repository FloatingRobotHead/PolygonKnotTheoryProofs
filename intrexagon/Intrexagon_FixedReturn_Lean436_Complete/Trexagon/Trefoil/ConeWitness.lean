import TrexagonCompat
import Trefoil.JetWitness
import Trefoil.Representatives

namespace Trefoil
open Set Cone

def MatchesCone (v : Fin 6 → Point) : Prop :=
  ∃ b ∈ Ioo (0:ℝ) 2, v = outer₁ b ∨ v = outer₂ b ∨ v = Cone.inner b

theorem MatchesCone.model {v : Fin 6 → Point} (matchV : MatchesCone v) :
    GeneralPosition v ∧ SamePolygonType v (outer₁ 1) := by
  obtain ⟨b,hb,cases⟩ := matchV
  obtain ⟨h₁,h₂,h₃⟩ := all_cone_models hb
  rcases cases with rfl|rfl|rfl
  · exact ⟨outer₁_generalPosition hb,h₁⟩
  · exact ⟨outer₂_generalPosition hb,h₂⟩
  · exact ⟨inner_generalPosition hb,h₃⟩

theorem source_of_cone_jets (K : AnalyticKnot) (p a : Fin 6 → ℝ) (q n k : Fin 6 → ℕ)
    (inside : ∀ i, p i ∈ Ioo 0 1) (positive : ∀ i, 0 < q i)
    (order : ∀ i j, i<j → p i < p j ∨ p i = p j ∧ q i = q j ∧ a i < a j)
    (qy : ∀ i, 3≤q i*n i) (qz : ∀ i, 6≤q i*k i)
    (hy : ∀ i, (K.coordAt 1 (p i)).order = n i) (hz : ∀ i, (K.coordAt 2 (p i)).order = k i)
    (cone : MatchesCone (fun i => jetVertex K (p i) (a i) (q i) (n i) (k i) (hy i) (hz i)))
    {m : Bool}
    (reference : AmbientIsotopic (range (polygonMap (toSpace ∘ outer₁ 1))) (torusTrefoil m)) :
    HasTrefoilHexagon K := by
  exact source_of_ordered_jets K p a q n k inside positive order qy qz hy hz
    cone.model.1 (cone.model.2.trans reference)

end Trefoil
