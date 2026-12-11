import TrexagonCompat
import PhysicalEventApproximation

namespace Trefoil.OneHole.Extraction

noncomputable def LossAtAllScales (K : AnalyticKnot) (a t i : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ E : Event K, LocalizedLoss K a t i ε E

noncomputable def ExcludesLoss (K : AnalyticKnot) (a t i : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ E : Event K, ¬ LocalizedLoss K a t i δ E

end Trefoil.OneHole.Extraction
