module

public import KnotRemanence.GPVReduction

@[expose] public section
namespace KnotRemanence

noncomputable section

variable {D G : Type*} [AddCommGroup G]

/-- Extend an actuality table to all mixed diagrams by recursion along
the descending reduction. Its value on virtual diagrams is a functional
on diagrams and needs no virtual Reidemeister invariance. -/
def DiagramReduction.extend (M : DiagramReduction D) (table : D → G) : D → G := by
  classical
  exact M.wf.fix (fun x rec => if hx : M.descending x then table x else
    (((M.step x).attach.map fun t => t.val.1 • rec t.val.2
      (M.step_earlier x hx t.val t.property))).sum)

open Classical in
theorem DiagramReduction.extend_eq (M : DiagramReduction D) (table : D → G) (x : D) :
    M.extend table x = if M.descending x then table x else M.evalStep (M.extend table) x := by
  classical
  unfold DiagramReduction.extend
  rw [WellFounded.fix_eq]
  split_ifs
  · rfl
  · change (((M.step x).attach.map fun t => t.val.1 • M.extend table t.val.2)).sum =
      ((M.step x).map fun t => t.1 • M.extend table t.2).sum
    exact congrArg List.sum (List.attach_map_val (l := M.step x)
      (f := fun t => t.1 • M.extend table t.2))

theorem DiagramReduction.extend_descending (M : DiagramReduction D) (table : D → G)
    {x : D} (hx : M.descending x) : M.extend table x = table x := by
  rw [M.extend_eq,if_pos hx]

theorem DiagramReduction.extend_step (M : DiagramReduction D) (table : D → G)
    (hterminal : ∀ x, M.descending x → M.step x = [(1,x)]) (x : D) :
    M.evalStep (M.extend table) x = M.extend table x := by
  by_cases hx : M.descending x
  · simp [DiagramReduction.evalStep,hterminal x hx]
  · exact ((M.extend_eq table x).trans (if_neg hx)).symm

/-- Formal extension preserves the original values on real diagrams as soon
as the geometric moves preserve them and the terminal table agrees. -/
theorem DiagramReduction.extend_agrees_on_real (M : DiagramReduction D)
    (real : D → Prop) (value table : D → G)
    (hreal : ∀ x, real x → ¬ M.descending x → ∀ t ∈ M.step x, real t.2)
    (hvalue : ∀ x, real x → M.evalStep value x = value x)
    (htable : ∀ x, real x → M.descending x → table x = value x) :
    ∀ x, real x → M.extend table x = value x := by
  intro x
  induction x using M.wf.induction with
  | h x ih =>
    intro hr
    by_cases hx : M.descending x
    · exact (M.extend_descending table hx).trans (htable x hr hx)
    · rw [M.extend_eq,if_neg hx,← hvalue x hr]
      unfold DiagramReduction.evalStep
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [ih t.2 (M.step_earlier x hx t ht) (hreal x hr hx t ht)]

variable {A : Type*} [DecidableEq A]

/-- The implication of the GPV reduction identities for arbitrary abelian
coefficients. The hypotheses are on the two reductions and the actuality
table, with no degree bound assumed on subdiagram coefficients. -/
theorem classical_subdiagram_formula_of_reductions (B : SubdiagramSystem A D)
    (P Q : DiagramReduction D) (real : D → Prop) (value table : D → G) (d : ℕ)
    (hterminal : ∀ x, P.descending x → P.step x = [(1,x)])
    (hreal : ∀ x, real x → ¬ P.descending x → ∀ t ∈ P.step x, real t.2)
    (hvalue : ∀ x, real x → P.evalStep value x = value x)
    (htable : ∀ x, real x → P.descending x → table x = value x)
    (hPQ : ∀ x, B.LocalSplit P.formalStep Q.formalStep x)
    (hchords : ∀ x, B.chords x ≤ d)
    (hdesc : ∀ x, Q.descending x → ∀ s ⊆ B.arrows x,
      P.extend table (B.restrict x s) = P.extend table x)
    (hdeg : ∀ x, ¬ Q.descending x → ∀ t ∈ Q.step x, B.degree x ≤ B.degree t.2) :
    ∃ w : D → G, (∀ x, d < B.degree x → w x = 0) ∧
      ∀ x, real x → value x = ∑ s ∈ (B.arrows x).powerset.filter (fun s => s.card ≤ d),
        w (B.restrict x s) := by
  let f := P.extend table
  have hP (x : D) : FreeAbelianGroup.lift f (P.formalStep x) = f x := by
    rw [P.eval_formalStep]
    exact P.extend_step table hterminal x
  have hz := B.bounded_coefficients_of_reduction P.formalStep Q f d hP hPQ hchords hdesc hdeg
  refine ⟨B.coefficient f,hz,fun x hx => ?_⟩
  exact (P.extend_agrees_on_real real value table hreal hvalue htable x hx).symm.trans
    (B.bounded_subdiagram_sum f d x hz)

end
end KnotRemanence
