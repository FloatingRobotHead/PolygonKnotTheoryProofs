import PhysicalReduction
import CenteredWeights
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight
noncomputable section

/-- A node carries every actual drawing of that signed positioned word.
Every value uses the same centered knot invariant and the canonical alternating
resolution on its drawing. This relation is fixed before choosing any moves. -/
def DrawingValue {G : Type*} [AddCommGroup G] (v : Curve → G) (X : Node) (z : G) : Prop :=
  ∃ D : Drawing X.1.val X.2, value v X.1.val X.2 D.shadow D.labels = z

theorem drawingValue_backward {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G)
    (inv : Invariant v) (ord : HasOrder (system d) v) :
    BackwardLaw (DrawingValue v) d := by
  rintro ⟨W,sg⟩ _ ⟨D,rfl⟩ budget a ha hb first
  let P : Physical := ⟨W,sg,D⟩
  let Q : Physical := ⟨⟨_,reverse_ordered W.property a⟩,_,D.switched ha hb⟩
  let J : Physical := ⟨⟨_,singularize_ordered W.property ha⟩,_,D.marked ha hb⟩
  let move : W.val.FirstMove := .arrow a ha hb first
  have identity := physical_eval v inv ord P budget move PUnit.unit
  have q : DrawingValue v (reversal (W,sg) a) (Q.eval v) := ⟨Q.drawing,rfl⟩
  have j : DrawingValue v (singularization (W,sg) ha) (J.eval v) := ⟨J.drawing,rfl⟩
  by_cases h : W.val.chordLabels.card < d
  · rw [ite_eq_left h]
    refine ⟨Q.eval v,J.eval v,q,j,?_⟩
    change Q.eval v + BackwardSplit.crossingCoeff sg a • J.eval v = P.eval v
    simpa only [physicalStep,P,Q,J,Physical.eval,move,h,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      one_smul,add_zero,BackwardSplit.crossingCoeff] using identity
  · rw [ite_eq_right h]
    have hz : Q.eval v = P.eval v := by
      simpa only [physicalStep,P,move,h,ite_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        one_smul,add_zero] using identity
    change DrawingValue v (reversal (W,sg) a) (P.eval v)
    rw [←hz]; exact q

/-- The germ determines the physical pull and both fresh signs. -/
def classicalRule : Rule := fun g =>
  ⟨PullRule.sameOrder g.endpoint g.pivotSign g.chordSign,
   PullRule.firstSign g.endpoint g.chordSign,PullRule.secondSign g.endpoint g.chordSign⟩

theorem drawingValue_pull {G : Type*} [AddCommGroup G] (v : Curve → G) (inv : Invariant v)
    (supply : ActualMoves) (d : ℕ) : PullLaw (DrawingValue v) classicalRule d := by
  rintro ⟨W,sg⟩ _ ⟨D,rfl⟩ _ a c e ha hc hb hi first
  obtain ⟨B,box⟩ := supply ⟨W,sg,D⟩ (.chord a c e ha hc hb hi first)
  refine ⟨B,?_⟩
  have ho := (fullPull classicalRule (W,sg) ha hc hb hi).1.property
  exact (chart_value v inv W.property ho rfl box.resolutions).symm

end
end KnotRemanence.Oriented.PullValue
