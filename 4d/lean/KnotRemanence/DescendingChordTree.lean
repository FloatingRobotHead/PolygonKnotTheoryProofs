module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section
namespace KnotRemanence
open Finset
noncomputable section

variable {V : Type*} {n : ℕ} (visits : Fin (n+1) → V)

/-- Each vertex is first seen at the least parameter bearing its label. -/
def firstChordVisit (hs : Function.Surjective visits) (v : V) : Fin (n+1) := by
  classical
  exact (univ.filter (fun i => visits i = v)).min' (by
    obtain ⟨i,hi⟩ := hs v
    exact ⟨i,by simp [hi]⟩)

theorem firstChordVisit_label (hs : Function.Surjective visits) (v : V) :
    visits (firstChordVisit visits hs v) = v := by
  classical
  unfold firstChordVisit
  have h := Finset.min'_mem (univ.filter (fun i => visits i = v)) (by
    obtain ⟨i,hi⟩ := hs v; exact ⟨i, by simp [hi]⟩)
  exact (Finset.mem_filter.mp h).2

theorem firstChordVisit_minimal (hs : Function.Surjective visits) (i : Fin (n+1)) :
    firstChordVisit visits hs (visits i) ≤ i := by
  classical
  unfold firstChordVisit
  exact Finset.min'_le _ _ (by simp)

theorem firstChordVisit_root (hs : Function.Surjective visits) :
    firstChordVisit visits hs (visits 0) = 0 := by
  apply le_antisymm (firstChordVisit_minimal visits hs 0)
  exact Fin.zero_le _

def chordTreeParent (hs : Function.Surjective visits) (v : V) : V :=
  visits ⟨(firstChordVisit visits hs v).val-1,
    lt_of_le_of_lt (Nat.sub_le _ _) (firstChordVisit visits hs v).isLt⟩

theorem chordTreeParent_root (hs : Function.Surjective visits) :
    chordTreeParent visits hs (visits 0) = visits 0 := by
  unfold chordTreeParent
  congr 1
  apply Fin.ext
  change (firstChordVisit visits hs (visits 0)).val - 1 = 0
  rw [firstChordVisit_root]
  rfl

/-- The edge before the first visit to a new vertex joins it to a previously
visited vertex. The argument allows repeated and consecutive labels. -/
theorem chordTreeParent_earlier (hs : Function.Surjective visits) {v : V}
    (hv : v ≠ visits 0) :
    (firstChordVisit visits hs (chordTreeParent visits hs v)).val <
      (firstChordVisit visits hs v).val := by
  have hpos : 0 < (firstChordVisit visits hs v).val := by
    by_contra! h
    have he : firstChordVisit visits hs v = 0 := Fin.ext (by change _ = (0 : ℕ); omega)
    exact hv ((firstChordVisit_label visits hs v).symm.trans (congrArg visits he))
  unfold chordTreeParent
  have he := firstChordVisit_minimal visits hs (⟨(firstChordVisit visits hs v).val-1,
    lt_of_le_of_lt (Nat.sub_le _ _) (firstChordVisit visits hs v).isLt⟩ : Fin (n+1))
  exact lt_of_le_of_lt he (Nat.sub_lt hpos (by decide))

/-- The first-visit edges form a rooted parent tree. Each nonroot parent
edge is literally an arc of the diagram's traversal. -/
theorem chordTreeParent_reaches_root (hs : Function.Surjective visits) (v : V) :
    ∃ k ≤ (firstChordVisit visits hs v).val,
      (chordTreeParent visits hs)^[k] v = visits 0 := by
  induction v using (measure (fun a => (firstChordVisit visits hs a).val)).wf.induction with
  | h v ih =>
    classical
    by_cases hv : v = visits 0
    · exact ⟨0,Nat.zero_le _,hv⟩
    · have he := chordTreeParent_earlier visits hs hv
      obtain ⟨k,hk,hr⟩ := ih (chordTreeParent visits hs v) he
      refine ⟨k+1,by omega,?_⟩
      rw [Function.iterate_succ_apply]
      exact hr

theorem chordTreeParent_edge (hs : Function.Surjective visits) {v : V}
    (hv : v ≠ visits 0) :
    ∃ i : Fin n, visits i.castSucc = chordTreeParent visits hs v ∧ visits i.succ = v := by
  let j := firstChordVisit visits hs v
  have hpos : 0 < j.val := by
    by_contra! h
    have he : j = 0 := Fin.ext (by change _ = (0 : ℕ); omega)
    exact hv ((firstChordVisit_label visits hs v).symm.trans (congrArg visits he))
  let i : Fin n := ⟨j.val-1,by have hj := j.isLt; omega⟩
  refine ⟨i,rfl,?_⟩
  have hj : i.succ = j := Fin.ext (by simp [i]; omega)
  rw [hj]
  exact firstChordVisit_label visits hs v

end
end KnotRemanence
