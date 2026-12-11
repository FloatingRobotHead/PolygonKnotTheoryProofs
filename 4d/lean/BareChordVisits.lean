import GlobalDrawingValue
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight GPVPositionedWord.ChordSplit
noncomputable section
def chordVisit {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg)
    (i : W.chordLabels) (e : Bool) : ℝ :=
  D.shadow.visit (D.labels ⟨i.val,Finset.mem_union_right _ i.property⟩,e)

/-- An equality of bare signed diagrams gives a finite correspondence of
actual chord sites that preserves both crossing signs and all geometric
comparisons among visits. The numerical labels and clocks may differ. -/
theorem bare_chord_visits {X Y : Node} (D : Drawing X.1.val X.2) (E : Drawing Y.1.val Y.2)
    (h : bare X = bare Y) :
    ∃ e : X.1.val.chordLabels ≃ Y.1.val.chordLabels,
      (∀ i, X.2 i.val = Y.2 (e i).val) ∧ ∀ i j b c,
        chordVisit D i b < chordVisit D j c ↔ chordVisit E (e i) b < chordVisit E (e j) c := by
  obtain ⟨φ⟩ := Quotient.exact h
  obtain ⟨r,hr⟩ := Rel.of_iso (keepArrows_ordered X.1.property ∅)
    (keepArrows_ordered Y.1.property ∅) φ
  let e : X.1.val.chordLabels ≃ Y.1.val.chordLabels := r.subtypeEquiv (fun i => hr.ch i)
  let ax (i : X.1.val.chordLabels) : X.1.val.ActiveLabel := ⟨i.val,Finset.mem_union_right _ i.property⟩
  let ay (i : Y.1.val.chordLabels) : Y.1.val.ActiveLabel := ⟨i.val,Finset.mem_union_right _ i.property⟩
  refine ⟨e,fun i => hr.sign i.val (Or.inr i.property),?_⟩
  intro i j b c
  exact ((D.shows.order (ax i) (ax j) b c).symm.trans
    (hr.lt i.val (Or.inr i.property) j.val (Or.inr j.property) b c)).trans
    (E.shows.order (ay (e i)) (ay (e j)) b c)

#print axioms bare_chord_visits
end
end KnotRemanence.Oriented.PullValue
