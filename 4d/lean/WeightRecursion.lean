import SignedMoveSplit
import ArrowShapeInversion
import KnotRemanence.GPVTerminalTable
namespace KnotRemanence.GPVPositionedWord.Weight
open Finset ChordSplit
noncomputable section

/-- Signed data of the two labels participating in a pull. The chart may use
the full relative order of their four visits. Deleting unrelated arrows leaves
all entries unchanged. -/
structure Germ where
  endpoint : Bool
  pivotSign : Bool
  chordSign : Bool
  pivotForward : Bool
  before : Bool → Bool → Bool
structure Chart where
  pairing : Bool
  leftSign : Bool
  rightSign : Bool
abbrev Rule := Germ → Chart

def germ (W : GPVPositionedWord) (sg : ℕ → Bool) (a c : ℕ) (e : Bool) : Germ :=
  ⟨e,sg a,sg c,W.forward a,fun i j => decide (W.pos (a,i) < W.pos (c,j))⟩

def chart {W : GPVPositionedWord} (rule : Rule) (sg : ℕ → Bool) (m : FirstMove W) : Chart :=
  match m with
  | .arrow .. => ⟨false,false,false⟩
  | .chord a c e .. => rule (germ W sg a c e)

abbrev Node := OrderedWord × (ℕ → Bool)
def cls (X : Node) : SignedDiagram := Quotient.mk diagramSetoid (X.1.1,X.2)
def bare (X : Node) : SignedDiagram := Quotient.mk diagramSetoid (X.1.1.keepArrows ∅,X.2)
def keep (X : Node) (s : Finset ℕ) : Node := (⟨X.1.1.keepArrows s,keepArrows_ordered X.1.2 s⟩,X.2)
def children (rule : Rule) (d : ℕ) (all : Bool) (X : Node) (m : FirstMove X.1.1) : List (ℤ × Node) :=
  let c := chart rule X.2 m
  (m.branches X.1.2 d all (fun a => if X.2 a then 1 else -1) (fun _ _ _ => c.pairing)).map
    (fun y => (y.1,(y.2,outputSigns m X.1.1 X.2 c.leftSign c.rightSign)))

def total {G : Type*} [AddCommGroup G] (l : List (ℤ × Node)) (f : Node → G) :=
  (l.map fun y => y.1 • f y.2).sum

def prior (d : ℕ) (Y X : Node) : Prop := GPVGapWord.Earlier d Y.1.1.gaps X.1.1.gaps

theorem wf (d : ℕ) : WellFounded (prior d) :=
  InvImage.wf _ (GPVGapWord.earlier_wf d)

theorem child_prior {d : ℕ} {rule : Rule} {all : Bool} {X : Node} {m : FirstMove X.1.1}
    {y : ℤ × Node} (hy : y ∈ children rule d all X m) : prior d y.2 X := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact m.branches_earlier X.1.2 d all _ _ b hb

theorem child_budget {d : ℕ} {rule : Rule} {all : Bool} {X : Node} {m : FirstMove X.1.1}
    (cap : X.1.1.chordLabels.card ≤ d) {y : ℤ × Node} (hy : y ∈ children rule d all X m) :
    X.1.1.degree ≤ y.2.1.1.degree ∧ y.2.1.1.chordLabels.card ≤ d := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact m.branches_preserve_degree_and_budget X.1.2 d all _ _ cap b hb

/-- The virtual all-subpacket reduction, with chord-only boundary values.
All over-degree inputs can be discarded at entry since their children never
return to the degree range. -/
def reduction (rule : Rule) (d : ℕ) (all : Bool) : DiagramReduction Node := by
  classical
  exact { descending := fun X => X.1.1.Terminal
          earlier := prior d, wf := wf d
          step := fun X => if h : X.1.1.Terminal then []
            else children rule d all X (Classical.choice (X.1.1.exists_firstMove h))
          step_earlier := by
            intro X hx y hy
            simp only [hx,dite_false] at hy
            exact child_prior hy }

theorem reduction_moves (rule : Rule) (d : ℕ) (all : Bool) (X : Node) (m : FirstMove X.1.1) :
    (reduction rule d all).step X = children rule d all X m := by
  classical
  haveI := firstMove_subsingleton X.1.2
  simp [reduction,m.nonterminal_of_move,Subsingleton.elim (α := FirstMove X.1.1) _ m]

variable {G : Type*} [AddCommGroup G]
def boundary (table : SignedDiagram → G) (X : Node) : G :=
  if X.1.1.arrows = ∅ then table (bare X) else 0

def rawWeight (rule : Rule) (d : ℕ) (table : SignedDiagram → G) : Node → G :=
  (reduction rule d true).extend (boundary table)

theorem raw_terminal (rule : Rule) (d : ℕ) (table : SignedDiagram → G) (X : Node)
    (h : X.1.1.Terminal) : rawWeight rule d table X = boundary table X :=
  (reduction rule d true).extend_descending _ h

theorem raw_step (rule : Rule) (d : ℕ) (table : SignedDiagram → G)
    (X : Node) (m : FirstMove X.1.1) :
    rawWeight rule d table X = total (children rule d true X m) (rawWeight rule d table) := by
  classical
  rw [rawWeight,DiagramReduction.extend_eq,if_neg (show ¬(reduction rule d true).descending X from m.nonterminal_of_move)]
  unfold DiagramReduction.evalStep
  rw [reduction_moves]
  rfl

theorem raw_high (rule : Rule) (d : ℕ) (table : SignedDiagram → G) (X : Node)
    (cap : X.1.1.chordLabels.card ≤ d) (hi : d < X.1.1.degree) : rawWeight rule d table X = 0 := by
  induction X using (wf d).induction with
  | h X ih =>
    by_cases ht : X.1.1.Terminal
    · rw [raw_terminal _ _ _ _ ht]
      apply if_neg
      intro he
      simp [degree,he] at hi
      omega
    · let m := Classical.choice (X.1.1.exists_firstMove ht)
      rw [raw_step _ _ _ _ m]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      have hb := child_budget cap hy
      rw [ih _ (child_prior hy) hb.2 (hi.trans_le hb.1),smul_zero]

#print axioms raw_high
end
end KnotRemanence.GPVPositionedWord.Weight
