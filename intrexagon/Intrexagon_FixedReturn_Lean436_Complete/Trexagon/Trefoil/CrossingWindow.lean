import TrexagonCompat
import InscribedTrefoilWithHole

namespace Trefoil.OneHole
open Set Filter
open scoped Topology

structure CrossingWindow (K : AnalyticKnot) where
  a : ℝ
  L : ℝ
  R : ℝ
  b : ℝ
  p : ℝ
  q : ℝ
  D : ResolvedSweep K a L R
  anchor : a∈Ico 0 1
  times : a<L ∧ L<p ∧ p<b ∧ b<q ∧ q<R ∧ R<a+1
  event : b∈D.events
  isolated : ∀ s∈Ioo p q, s∈D.events ↔ s=b
  crossing : ∃ X, D.segments ∩ edge (K.curve a) (K.curve b) '' Icc 0 1 = {X} ∧
    ∀ W : Set Space, IsOpen W → X∈W → ∀ᶠ s in 𝓝 b,
      Slide.SourceFan.RelativeMotion (D.segments \ W) (D.withSegments (D.segments \ W) b)
        (D.withSegments (D.segments \ W) s)

abbrev Event.toCrossingWindow {K : AnalyticKnot} (E : Event K) : CrossingWindow K :=
  ⟨E.a,E.L,E.R,E.b,E.p,E.q,E.D,E.anchor,E.times,E.event,E.isolated,E.crossing⟩

instance {K : AnalyticKnot} : CoeOut (Event K) (CrossingWindow K) := ⟨Event.toCrossingWindow⟩

end Trefoil.OneHole
