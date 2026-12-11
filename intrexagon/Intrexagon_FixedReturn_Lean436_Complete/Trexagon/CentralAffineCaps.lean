import TrexagonCompat
import CentralAffineMarkedChart

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

namespace MarkedCrossingChart

theorem central_cap_formula {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (affine : ∀ p q t, C.box E.b ((1-t) • p+t • q) =
      edge (C.box E.b p) (C.box E.b q) t)
    (z u : Time) :
    C.endCap E.b z u = edge
      (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
        (C.fixedMark E.b z))
      (edge (K.curve E.a) (K.curve E.b) (C.movingMark E.b z)) u := by
  have coords : (z.val,(u:ℂ)*crossingStrand (C.height E.b) z) =
      (1-u.val) • (z.val,(0:ℂ))+u.val • (z.val,crossingStrand (C.height E.b) z) := by
    apply Prod.ext
    · simp; ring
    · simp [Complex.real_smul]
  change C.box E.b (z.val,(u:ℂ)*crossingStrand (C.height E.b) z) = _
  rw [coords,affine]
  have marks := C.marks.self_of_nhds z
  exact congrArg₂ (fun A B => edge A B (u:ℝ)) marks.2.2.1 marks.2.2.2

theorem central_component_formula {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (affine : ∀ p q t, C.box E.b ((1-t) • p+t • q) =
      edge (C.box E.b p) (C.box E.b q) t) (e : Bool) :
    C.componentTrace E.b e =
      (E.D.editedSource '' C.sourceTail E.b e ∪
        edge (K.curve E.a) (K.curve E.b) '' C.returnTail E.b e) ∪
      range (fun u : Time => edge
        (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
        (C.fixedMark E.b (face e)))
        (edge (K.curve E.a) (K.curve E.b) (C.movingMark E.b (face e))) u) := by
  unfold componentTrace
  congr 1
  apply congrArg range
  funext u
  exact C.central_cap_formula affine (face e) u

end MarkedCrossingChart

theorem physical_central_caps_are_straight {K : AnalyticKnot} (E : OneHole.Event K)
    (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow, ∀ z u : Time,
      C.endCap E.b z u = edge
        (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
          (C.fixedMark E.b z))
        (edge (K.curve E.a) (K.curve E.b) (C.movingMark E.b z)) u := by
  obtain ⟨C,affine⟩ := marked_crossing_chart_central_affine E F
  exact ⟨C,C.central_cap_formula affine⟩

end
end Trefoil.Tangle
