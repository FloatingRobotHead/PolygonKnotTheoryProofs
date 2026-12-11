import TrexagonCompat
import TrexagonActualSampling
import TrexagonReversalAffine
import TrexagonDirectSamplingEndpoint
import ReversePrivateProtection
import KnotAffineTransport

namespace Trefoil.RankThreeReversal
open Set DirectSampling EndpointBall OneHole.Extraction
noncomputable section

noncomputable def ordinate (K : AnalyticKnot) (i : Fin 3) (s : ℝ) : ℝ := K.curve s i

theorem hexagon_of_signed_samples (K : AnalyticKnot)
    (signed : HasSignedSamples (ordinate K 0) (ordinate K 1) (ordinate K 2)) :
    HasTrefoilHexagon K := by
  obtain ⟨t,σ,ordered,span,signs⟩ := signed
  exact hasHexagon_of_chamberSamples K ⟨t,ordered,span,σ,signs⟩

theorem four_tests_both_orientations (K : AnalyticKnot) {A C B D b c : ℝ}
    (m : SamplingMarks (ordinate K 0) (ordinate K 1) (ordinate K 2) A C B D b c)
    (no : ¬HasTrefoilHexagon K) :
    FourTests (ordinate K 1) (ordinate K 2) A C B b c ∧
    FourTests (revY (ordinate K 1)) (revZ (ordinate K 1) (ordinate K 2))
      (-D) (-B) (-C) (1-c) (1-b) := by
  have cx : Continuous (ordinate K 0) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.comp (K.analytic.contDiff (n:=1)).continuous
  refine ⟨four_tests_of_no_signed_samples m cx (fun hit => no (hexagon_of_signed_samples K hit)),?_⟩
  let J := reverseSource (affineKnot K reverseSpatial)
  have cn : Continuous (fun u => 1 - ordinate K 0 (-u)) :=
    continuous_const.sub (cx.comp continuous_neg)
  apply four_tests_of_no_signed_samples m.reversed cn
  intro hit
  have jhex := hexagon_of_signed_samples J hit
  exact no ((hasTrefoilHexagon_affine_iff K reverseSpatial).mp (trexagon_of_reversed_source jhex))

end
end Trefoil.RankThreeReversal
