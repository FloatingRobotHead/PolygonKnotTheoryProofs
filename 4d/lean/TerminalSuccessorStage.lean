import TerminalSuccessor
import ProtectedForestGerms
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock
open Set Filter Topology GPVPositionedWord MarkedPlane CompactChartMotion
open scoped ContDiff
noncomputable section
variable {W V : GPVPositionedWord} {sg tg : ℕ→Bool} {D : Drawing W sg} {E : Drawing V tg}
    {r : W.chordLabels ≃ V.chordLabels} (C : TreeClock D E r)

/-- The actual finite geometric successor maintains the entire forest, both
seam germs and both branches of every processed crossing, along with positive
orientation and smoothness needed for the next step. -/
theorem Stage.successor {s : Finset W.chordLabels} (P : C.Stage s)
    (ow : W.Ordered) (ov : V.Ordered) (tw : W.Terminal) (tv : V.Terminal)
    (intD : ∀ i, 0<D.shadow.visit i) (intE : ∀ i, 0<E.shadow.visit i)
    (clock : ContDiff ℝ ∞ C.f) (speed : ∀ x, 0<deriv C.f x)
    (k : W.chordLabels) (spec : ∀ j, j∈s ↔ chordVisit D j false < chordVisit D k false)
    (sign : sg k.val=tg (r k).val) : Nonempty (C.Stage (insert k s)) := by
  obtain ⟨M,S,sm,compact,avoid,sup,edge,branches⟩ := P.attach_edge_and_branches C ow ov tw tv intD clock speed k spec sign
  have fix (p) (h : p ∈ E.forest (s.image r)) := sup 1 p (fun z => Set.disjoint_left.mp avoid z h)
  let Q := P.toPartial.attach k M fix edge
  obtain ⟨z,o,old⟩ := P.toPartial.preserve_arms M compact sup avoid intE P.atZero P.atOne P.branches
  refine ⟨⟨Q,P.smooth.trans sm,PositiveEnd.trans P.smooth sm P.positive (positive_of_supported sm compact sup),
    z,o,fun j h b => ?_⟩⟩
  rcases Finset.mem_insert.mp h with rfl | h
  · exact branches b
  · exact old j h b

end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock
#print axioms KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Stage.successor
