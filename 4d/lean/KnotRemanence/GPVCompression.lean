module

public import KnotRemanence.GPVWeights
public import KnotRemanence.FiniteType

@[expose] public section
namespace KnotRemanence

noncomputable section

variable {A G P : Type*} [DecidableEq A] [Fintype A] [AddCommGroup G]

def shapeValue (w : ArrowShape → G) (d : ℕ) (D : DiagramData A) : G :=
  ∑ s ∈ D.activeArrows.powerset.filter (fun s => s.card ≤ d), w (selectData D s).arrowShape

theorem shapeValue_map {H : Type*} [AddCommGroup H] (φ : G →+ H)
    (w : ArrowShape → G) (d : ℕ) (D : DiagramData A) :
    φ (shapeValue w d D) = shapeValue (fun a => φ (w a)) d D := by
  exact map_sum φ _ _

/-- The full formula on diagrams representing a classical value, at a cut
used to read the linear order. The diagram-to-object relation is supplied
by the geometric realization layer. -/
def HasShapeFormula (rep : P → DiagramData A → Prop) (v : P → G) (d : ℕ) : Prop :=
  ∃ w : ArrowShape → G, ∀ p D, rep p D → v p = shapeValue w d D

theorem HasShapeFormula.map {H : Type*} [AddCommGroup H]
    {rep : P → DiagramData A → Prop} {v : P → G} {d : ℕ}
    (h : HasShapeFormula rep v d) (φ : G →+ H) :
    HasShapeFormula rep (fun p => φ (v p)) d := by
  obtain ⟨w,hw⟩ := h
  exact ⟨fun a => φ (w a),fun p D hp => (congrArg φ (hw p D hp)).trans (shapeValue_map φ w d D)⟩

/-- It suffices to prove the bounded formula for the universal normalized
invariant. The same formula then works over any target abelian group. -/
theorem universal_shape_formula_specializes {K S : Type*} {d : ℕ}
    (R : ResolutionSystem K S d) (rep : K → DiagramData A → Prop)
    (h : HasShapeFormula rep (universalValue R) d)
    (v : K → G) (hv : HasOrder R v) :
    HasShapeFormula rep (normalizeValue R v) d := by
  have h' := h.map (factorInvariant R (normalizeValue R v)
    (normalizeValue_hasOrder R v hv) (normalizeValue_normalized R v))
  simpa only [factorInvariant_apply] using h'

/-- The deletion data of chunk 6, without an invariant or a guessed list of
subdiagram terms. These fields capture just the size and diagram properties. -/
structure DeletionDiagramGeometry (size : P → ℕ) (n : ℕ) (p q : P)
    (A : Type*) [DecidableEq A] where
  leftLength : ℕ
  rightLength : ℕ
  size_count : leftLength + rightLength + 4 = n
  r : ℕ
  r_eq : r = (leftLength + 1) / 2 + (rightLength + 1) / 2
  plus : Cube r → P
  minus : Cube r → P
  plus_origin : plus (zeroCube r) = p
  minus_origin : minus (zeroCube r) = q
  smaller : ∀ x, x ≠ zeroCube r → size (plus x) < n ∧ size (minus x) < n
  diagrams : DiagramCrossing r A

/-- A single bounded shape formula provides every term of the deletion
expansion. The weights and the selection list are independent of the state. -/
def DeletionDiagramGeometry.toGaussDeletionData {size : P → ℕ} {n d : ℕ} {p q : P} {v : P → G}
    (geom : DeletionDiagramGeometry size n p q A)
    (rep : P → DiagramData A → Prop) (h : HasShapeFormula rep v d)
    (hp : ∀ x, rep (geom.plus x) (geom.diagrams.plus.diagram x))
    (hq : ∀ x, rep (geom.minus x) (geom.diagrams.minus.diagram x)) :
    GaussDeletionData size v n d p q A where
  leftLength := geom.leftLength
  rightLength := geom.rightLength
  size_count := geom.size_count
  r := geom.r
  r_eq := geom.r_eq
  plus := geom.plus
  minus := geom.minus
  plus_origin := geom.plus_origin
  minus_origin := geom.minus_origin
  smaller := geom.smaller
  diagrams := geom.diagrams
  weight := fun _ data => Classical.choose h data.arrowShape
  selections := boundedSelections A d
  bounded := fun _ hs => mem_boundedSelections.mp hs
  plus_formula := fun x => (Classical.choose_spec h _ _ (hp x)).trans
    (gaussValue_shape_formula (Classical.choose h) _ _).symm
  minus_formula := fun x => (Classical.choose_spec h _ _ (hq x)).trans
    (gaussValue_shape_formula (Classical.choose h) _ _).symm

theorem crossing_preserves_value_from_shape_formula {size : P → ℕ} {n d : ℕ} {p q : P}
    {v : P → G} (geom : DeletionDiagramGeometry size n p q A)
    (rep : P → DiagramData A → Prop) (h : HasShapeFormula rep v d)
    (hp : ∀ x, rep (geom.plus x) (geom.diagrams.plus.diagram x))
    (hq : ∀ x, rep (geom.minus x) (geom.diagrams.minus.diagram x))
    (hd : 1 ≤ d) (hn : 4*d < n) (hsmall : ∀ z, size z < n → v z = 0) : v p = v q :=
  crossing_preserves_value_from_gauss hd hn (geom.toGaussDeletionData rep h hp hq) hsmall

end
end KnotRemanence
