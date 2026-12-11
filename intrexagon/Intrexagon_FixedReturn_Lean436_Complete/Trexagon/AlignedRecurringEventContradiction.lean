import TrexagonCompat
import TrexagonDirectAlignedEvent

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Tangle

theorem exclude_recurring_marked_event {K : AnalyticKnot} {a t i : ℝ}
    (knotted : ¬ IsUnknot (range K.curve)) (loss : LossAtAllScales K a t i)
    (good : GoodPlaneAnchor K a) (D : ContactRuling K a t)
    (noHex : ¬ HasTrefoilHexagon K)
    (clear : ∀ j ∈ physicalSites K a t, ∃ ε>0, ∀ E : Event K,
      LocalizedLoss K a t j ε E → ∀ C : MarkedCrossingChart E.toCrossingWindow,
        Disjoint (AlignedCut.sweep (K.curve E.b) (lateBuffer C))
          (closedArc K E.a (E.D.cut C.i).1 ∪ earlyBuffer C) ∧
        Disjoint (AlignedCut.sweep (K.curve E.b) (closedArc K (E.D.cut C.i).2 E.b))
          (earlyBuffer C)) : False := by
  obtain ⟨j,site,recur⟩ := fixed_site_with_marked_buffers knotted loss good D
  obtain ⟨ε,ep,all⟩ := clear j site
  obtain ⟨E,loc,terminal,C,G,_,cut,aff,_,_⟩ := recur ε ep
  obtain ⟨late,early⟩ := all E loc C
  exact exclude_marked_event C terminal aff cut noHex late early

end Trefoil.OneHole.Extraction.DirectAligned
