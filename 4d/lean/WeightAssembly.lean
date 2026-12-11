import WeightNaturality
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit
noncomputable section
variable {G : Type*} [AddCommGroup G]

/-- The only geometric inputs. Values are witnesses on actual drawings; two
values on the same nonterminal signed diagram need not be identified in advance. -/
structure Geometry (real : Node → G → Prop) (rule : Rule) (d : ℕ) : Prop where
  terminal : ∀ X Y x y, real X x → real Y y → X.1.1.Terminal → Y.1.1.Terminal →
    bare X = bare Y → x = y
  move : ∀ X x, real X x → X.1.1.chordLabels.card ≤ d → ∀ m : FirstMove X.1.1,
    ∃ F : Node → G, (∀ y ∈ children rule d false X m, real y.2 (F y.2)) ∧
      total (children rule d false X m) F = x

def terminalValue (real : Node → G → Prop) (key : SignedDiagram) : G := by
  classical
  exact if h : ∃ x, ∃ X, real X x ∧ X.1.1.Terminal ∧ bare X = key then Classical.choose h else 0

theorem terminal_agrees {real : Node → G → Prop} {rule : Rule} {d : ℕ}
    (geo : Geometry real rule d) {X : Node} {x : G} (hr : real X x) (ht : X.1.1.Terminal) :
    terminalValue real (bare X) = x := by
  classical
  have e : ∃ z, ∃ Y, real Y z ∧ Y.1.1.Terminal ∧ bare Y = bare X := ⟨x,X,hr,ht,rfl⟩
  rw [terminalValue,dite_eq_left e]
  obtain ⟨Y,hy,ht',key⟩ := Classical.choose_spec e
  exact geo.terminal Y X _ x hy hr ht' ht key

/-- On any signed diagram class with an ordered presentation, take its recursive
all-subpacket evaluation. The value is independent of the presentation. -/
def classWeight (rule : Rule) (d : ℕ) (tbl : SignedDiagram → G) (k : SignedDiagram) : G := by
  classical
  exact if e : ∃ X : Node, cls X = k then rawWeight rule d tbl (Classical.choose e) else 0

theorem classWeight_eq (rule : Rule) (d : ℕ) (tbl : SignedDiagram → G) (X : Node) :
    classWeight rule d tbl (cls X) = rawWeight rule d tbl X := by
  classical
  have e : ∃ Y : Node, cls Y = cls X := ⟨X,rfl⟩
  unfold classWeight; rw [dite_eq_left e]
  obtain ⟨iso⟩ := Quotient.exact (Classical.choose_spec e)
  obtain ⟨r,h⟩ := Rel.of_iso (Classical.choose e).1.2 X.1.2 iso
  exact raw_natural rule d tbl _ _ r h

def expand (F : SignedDiagram → G) (X : Node) : G :=
  ∑ t ∈ X.1.1.arrows.powerset, F (cls (keep X t))

private theorem expansion_eval (F : SignedDiagram → G) (X : Node) :
    FreeAbelianGroup.lift F (expansion X.1.1 X.2) = expand F X := by
  simp [expansion,expand,term,cls,keep]

private theorem total_map {H : Type*} [AddCommGroup H] (φ : G →+ H) (l : List (ℤ × Node)) (f : Node → G) :
    φ (total l f) = total l (φ ∘ f) := by
  simp [total,map_list_sum,List.map_map,Function.comp_def,map_zsmul]

private theorem expand_terminal {rule : Rule} {d : ℕ} (tbl : SignedDiagram → G)
    (X : Node) (ht : X.1.1.Terminal) :
    expand (classWeight rule d tbl) X = tbl (bare X) := by
  classical
  unfold expand
  rw [Finset.sum_eq_single ∅]
  · rw [classWeight_eq,raw_terminal _ _ _ _ (terminal_keepArrows ht ∅)]
    simp [boundary,bare,keep,keepArrows]
  · intro s hs ne
    rw [classWeight_eq,raw_terminal _ _ _ _ (terminal_keepArrows ht s)]
    have eq := inter_eq_right.mpr (mem_powerset.mp hs)
    simp [boundary,keep,keepArrows,eq,ne]
  · simp

/-- Ordinary reduction preserves the sum of the recursively constructed
coefficients. Use the companion's formal identity before applying the scalar
coefficient, so fresh labels and repeated shapes are counted correctly. -/
theorem expand_move (rule : Rule) (d : ℕ) (tbl : SignedDiagram → G) (X : Node)
    (m : FirstMove X.1.1) :
    total (children rule d false X m) (expand (classWeight rule d tbl)) =
      expand (classWeight rule d tbl) X := by
  classical
  let W := X.1.1
  let C := chart rule X.2 m
  let F := classWeight rule d tbl
  let φ := FreeAbelianGroup.lift F
  let A := W.arrows.erase m.pivot
  have hp : m.pivot ∈ W.arrows := by cases m <;> assumption
  have liftExp : (φ ∘ (fun Y : Node => expansion Y.1.1 Y.2)) = expand F :=
    funext (fun Y => expansion_eval F Y)
  rw [← liftExp,← total_map,total_step rule d false X m expansion]
  have sp := chosen_signed_move_split X.1.2 m d X.2 (fun _ _ _ => C.pairing) C.leftSign C.rightSign
  dsimp only at sp
  rw [sp,map_sum]
  have eq (t : Finset ℕ) (ht : t ∈ A.powerset) :
      φ (stepValue d true (fun _ a => if X.2 a then (1:ℤ) else -1) (fun _ _ _ _ => C.pairing)
        (keep X (insert m.pivot t)).1
        (fun P => term P (outputSigns m (W.keepArrows (insert m.pivot t)) X.2 C.leftSign C.rightSign))) =
        F (cls (keep X (insert m.pivot t))) := by
    let s := insert m.pivot t
    have mem : m.pivot ∈ s := mem_insert_self ..
    let V := keep X s
    let k := m.keep s mem
    have tChart : chart rule X.2 k = C := by cases m <;> rfl
    have signs (P : GPVPositionedWord) :
        outputSigns k V.1.1 V.2 (chart rule V.2 k).leftSign (chart rule V.2 k).rightSign =
          outputSigns m (W.keepArrows s) X.2 C.leftSign C.rightSign := by cases m <;> rfl
    have aux := total_step rule d true V k term
    change φ _ = classWeight rule d tbl (cls V)
    rw [classWeight_eq,raw_step rule d tbl V k]
    have liftTerm : (φ ∘ (fun Z : Node => term Z.1.1 Z.2)) = rawWeight rule d tbl :=
      funext (fun Z => (FreeAbelianGroup.lift_apply_of F (cls Z)).trans (classWeight_eq rule d tbl Z))
    rw [← liftTerm,← total_map,aux]
    congr 1
    cases m <;> rfl 
  have rhs := Finset.sum_powerset_insert (Finset.notMem_erase m.pivot W.arrows)
    (fun t => F (cls (keep X t)))
  rw [insert_erase hp] at rhs
  rw [liftExp]
  change _ = ∑ t ∈ W.arrows.powerset, F (cls (keep X t))
  rw [rhs,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [map_add]
  exact (congrArg₂ (· + ·) (eq t ht) (FreeAbelianGroup.lift_apply_of F (cls (keep X t)))).trans (add_comm _ _)

/-- Agreement on every realized drawing follows by induction over the actual
ordinary reducer. No value is supplied on an unrealizable drawing. -/
theorem value_eq_expansion {real : Node → G → Prop} {d : ℕ} {rule : Rule}
    (geo : Geometry real rule d) (X : Node) (x : G) (hr : real X x)
    (cap : X.1.1.chordLabels.card ≤ d) :
    x = expand (classWeight rule d (terminalValue real)) X := by
  induction X using (wf d).induction generalizing x with
  | h X ih =>
    by_cases ht : X.1.1.Terminal
    · exact (terminal_agrees geo hr ht).symm.trans (expand_terminal _ X ht).symm
    · let m := Classical.choice (X.1.1.exists_firstMove ht)
      obtain ⟨F,realChild,value⟩ := geo.move X x hr cap m
      rw [← value,← expand_move rule d (terminalValue real) X m]
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      rw [ih y.2 (child_prior hy) (F y.2) (realChild y hy) (child_budget cap hy).2]

end
end KnotRemanence.GPVPositionedWord.Weight
