module

public import KnotRemanence.GPVPositionedReduction
public import KnotRemanence.GPVExtension

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

variable {D C A G : Type*} [AddCommGroup G] [DecidableEq A]

/-- One may assign zero to any chord class without a real descending
representative. The GPV algebra requires agreement only on classes
that the real reduction can actually reach. -/
def descendingTable (real desc : D → Prop) (key : D → C) (value : D → G) (c : C) : G := by
  classical
  exact if h : ∃ x, real x ∧ desc x ∧ key x = c then value (Classical.choose h) else 0

theorem descendingTable_agrees (real desc : D → Prop) (key : D → C) (value : D → G)
    (hclass : ∀ x y, real x → desc x → real y → desc y → key x = key y → value x = value y)
    {x : D} (hx : real x) (hd : desc x) :
    descendingTable real desc key value (key x) = value x := by
  classical
  have h : ∃ y, real y ∧ desc y ∧ key y = key x := ⟨x,hx,hd,rfl⟩
  unfold descendingTable
  rw [dite_eq_left h]
  obtain ⟨hy,hy',he⟩ := Classical.choose_spec h
  exact hclass _ _ hy hy' hx hd he

/-- Treat terminal diagrams as fixed points, preserving all reduction
branches and rank checks at nonterminal diagrams. -/
def DiagramReduction.withTerminalIdentity (M : DiagramReduction D) : DiagramReduction D := by
  classical
  exact { M with
    step := fun x => if M.descending x then [(1,x)] else M.step x
    step_earlier := fun x hx t ht => M.step_earlier x hx t (by simpa [hx] using ht) }

theorem DiagramReduction.withTerminalIdentity_terminal (M : DiagramReduction D) (x : D)
    (hx : M.descending x) : M.withTerminalIdentity.step x = [(1,x)] := by
  classical
  simp [DiagramReduction.withTerminalIdentity,hx]

theorem DiagramReduction.withTerminalIdentity_nonterminal (M : DiagramReduction D) (x : D)
    (hx : ¬ M.descending x) : M.withTerminalIdentity.step x = M.step x := by
  classical
  simp [DiagramReduction.withTerminalIdentity,hx]

theorem DiagramReduction.formalStep_of_identity (M : DiagramReduction D) (x : D)
    (h : M.step x = [(1,x)]) : M.formalStep x = FreeAbelianGroup.of x := by
  simp [DiagramReduction.formalStep,DiagramReduction.evalStep,h]

/-- The split of the two reductions on a common terminal diagram follows
from the fixed-point convention. Only nonterminal moves need a chart. -/
theorem SubdiagramSystem.localSplit_terminal (B : SubdiagramSystem A D)
    (P Q : DiagramReduction D) (x : D) (hp : P.descending x) (hq : Q.descending x) :
    B.LocalSplit P.withTerminalIdentity.formalStep Q.withTerminalIdentity.formalStep x := by
  classical
  let s := B.arrows x
  have hs : s ∈ s.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  have hsubset : {s} ⊆ s.powerset := Finset.singleton_subset_iff.mpr hs
  refine ⟨{s},hsubset,Finset.mem_singleton_self _,?_⟩
  have hp' := P.withTerminalIdentity.formalStep_of_identity x (P.withTerminalIdentity_terminal x hp)
  have hq' := Q.withTerminalIdentity.formalStep_of_identity x (Q.withTerminalIdentity_terminal x hq)
  rw [hp']
  simp only [FreeAbelianGroup.lift_apply_of,Finset.sum_singleton,s,B.restrict_all,hq']
  unfold SubdiagramSystem.zeta
  have hsplit := Finset.sum_sdiff hsubset (f := fun t => FreeAbelianGroup.of (B.restrict x t))
  simpa only [s,Finset.sum_singleton,B.restrict_all,add_comm] using hsplit.symm

/-- The terminal input needed by the reduction is uniqueness of the
value on real descending representatives in each signed chord class.
The proof imposes no realizability condition on other classes. -/
theorem classical_subdiagram_formula_of_terminal_classification (B : SubdiagramSystem A D)
    (P Q : DiagramReduction D) (real : D → Prop) (key : D → C) (value : D → G) (d : ℕ)
    (hterminal : ∀ x, P.descending x → P.step x = [(1,x)])
    (hreal : ∀ x, real x → ¬ P.descending x → ∀ t ∈ P.step x, real t.2)
    (hvalue : ∀ x, real x → P.evalStep value x = value x)
    (hclass : ∀ x y, real x → P.descending x → real y → P.descending y →
      key x = key y → value x = value y)
    (hPQ : ∀ x, B.LocalSplit P.formalStep Q.formalStep x)
    (hchords : ∀ x, B.chords x ≤ d)
    (hdesc : ∀ x, Q.descending x → P.descending x)
    (hrestrict : ∀ x s, P.descending x → s ⊆ B.arrows x → P.descending (B.restrict x s))
    (hkey : ∀ x s, s ⊆ B.arrows x → key (B.restrict x s) = key x)
    (hdeg : ∀ x, ¬ Q.descending x → ∀ t ∈ Q.step x, B.degree x ≤ B.degree t.2) :
    ∃ w : D → G, (∀ x, d < B.degree x → w x = 0) ∧
      ∀ x, real x → value x = ∑ s ∈ (B.arrows x).powerset.filter (fun s => s.card ≤ d),
        w (B.restrict x s) := by
  let table : D → G := descendingTable real P.descending key value ∘ key
  refine classical_subdiagram_formula_of_reductions B P Q real value table d
    hterminal hreal hvalue (fun x hr hd => descendingTable_agrees _ _ _ _ hclass hr hd)
    hPQ hchords ?_ hdeg
  intro x hd s hs
  have hp := hdesc x hd
  rw [P.extend_descending table (hrestrict x s hp hs),P.extend_descending table hp]
  exact congrArg (descendingTable real P.descending key value) (hkey x s hs)

end
end KnotRemanence
