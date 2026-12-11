import TrexagonCompat
import NondevelopableIntervalPartition

namespace Trefoil.Nondevelopable.IntervalPartition
open Set

theorem gapStart_hole_incidence {n : ℕ} {a : ℝ} (left right : Fin n → ℝ)
    (lower : ∀ j, a<left j) (width : ∀ j, left j<right j)
    (ordered : ∀ i j, i<j → right i<left j)
    (i : Fin (n+1)) (j : Fin n)
    (member : gapStart a right i∈Icc (left j) (right j)) : i=j.succ := by
  have positive : 0 < i.val := by
    by_contra no
    have zero : i.val=0 := by omega
    have start : gapStart a right i=a := by simp [gapStart,zero]
    rw [start] at member
    exact (not_le_of_gt (lower j)) member.1
  let k : Fin n := ⟨i.val-1,by omega⟩
  have start : gapStart a right i=right k := by simp only [gapStart,dif_pos positive,k]
  rw [start] at member
  have same : k=j := by
    rcases lt_trichotomy k j with lt|eq|gt
    · exact False.elim ((not_le_of_gt (ordered k j lt)) member.1)
    · exact eq
    · exact False.elim ((not_le_of_gt ((ordered j k gt).trans (width k))) member.2)
  apply Fin.ext
  have values := congrArg Fin.val same
  dsimp only [k] at values
  simp only [Fin.val_succ]
  omega

theorem gapEnd_hole_incidence {n : ℕ} {b : ℝ} (left right : Fin n → ℝ)
    (upper : ∀ j, right j<b) (width : ∀ j, left j<right j)
    (ordered : ∀ i j, i<j → right i<left j)
    (i : Fin (n+1)) (j : Fin n)
    (member : gapEnd b left i∈Icc (left j) (right j)) : i=j.castSucc := by
  have below : i.val < n := by
    by_contra no
    have last : gapEnd b left i=b := by simp only [gapEnd,dif_neg no]
    rw [last] at member
    exact (not_le_of_gt (upper j)) member.2
  let k : Fin n := ⟨i.val,below⟩
  have finish : gapEnd b left i=left k := by simp only [gapEnd,dif_pos below,k]
  rw [finish] at member
  have same : k=j := by
    rcases lt_trichotomy k j with lt|eq|gt
    · exact False.elim ((not_le_of_gt ((width k).trans (ordered k j lt))) member.1)
    · exact eq
    · exact False.elim ((not_le_of_gt (ordered j k gt)) member.2)
  apply Fin.ext
  change i.val=j.val
  exact congrArg (fun x : Fin n => x.val) same

end Trefoil.Nondevelopable.IntervalPartition
