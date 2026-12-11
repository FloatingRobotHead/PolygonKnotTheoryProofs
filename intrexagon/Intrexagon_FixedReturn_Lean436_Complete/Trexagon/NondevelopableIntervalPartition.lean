import TrexagonCompat
import NondevelopableSourceStation
import Mathlib.Data.Finset.Max

namespace Trefoil.Nondevelopable.IntervalPartition
open Set
noncomputable section

noncomputable def gapStart {n : ℕ} (a : ℝ) (right : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  if h : 0 < i.val then right ⟨i.val-1,by omega⟩ else a

noncomputable def gapEnd {n : ℕ} (b : ℝ) (left : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  if h : i.val < n then left ⟨i.val,h⟩ else b

@[simp] theorem gapStart_zero {n : ℕ} (a : ℝ) (right : Fin n → ℝ) :
    gapStart a right 0=a := by simp [gapStart]

@[simp] theorem gapStart_succ {n : ℕ} (a : ℝ) (right : Fin n → ℝ) (i : Fin n) :
    gapStart a right i.succ=right i := by simp [gapStart]

@[simp] theorem gapEnd_castSucc {n : ℕ} (b : ℝ) (left : Fin n → ℝ) (i : Fin n) :
    gapEnd b left i.castSucc=left i := by simp [gapEnd,i.isLt]

@[simp] theorem gapEnd_last {n : ℕ} (b : ℝ) (left : Fin n → ℝ) :
    gapEnd b left (Fin.last n)=b := by simp [gapEnd]

variable {n : ℕ} {a b : ℝ} (left right : Fin n → ℝ)
variable (ab : a<b) (lower : ∀ i, a<left i) (width : ∀ i, left i<right i)
variable (upper : ∀ i, right i<b) (ordered : ∀ i j, i<j → right i<left j)

include ab lower width upper ordered in
theorem gap_bounds (i : Fin (n+1)) :
    a≤gapStart a right i ∧ gapStart a right i<gapEnd b left i ∧ gapEnd b left i≤b := by
  have startLow : a≤gapStart a right i := by
    unfold gapStart
    split_ifs with hi
    · exact ((lower _).trans (width _)).le
    · exact le_rfl
  have endHigh : gapEnd b left i≤b := by
    unfold gapEnd
    split_ifs with hi
    · exact ((width _).trans (upper _)).le
    · exact le_rfl
  refine ⟨startLow,?_,endHigh⟩
  unfold gapStart gapEnd
  split_ifs with hi hj hj
  · apply ordered
    change i.val-1 < i.val
    omega
  · exact upper _
  · exact lower _
  · exact ab

include width ordered in
theorem gaps_ordered {i j : Fin (n+1)} (ij : i<j) :
    gapEnd b left i<gapStart a right j := by
  have ii : i.val < n := by omega
  have jp : 0 < j.val := by omega
  simp only [gapEnd,dif_pos ii,gapStart,dif_pos jp]
  let u : Fin n := ⟨i.val,ii⟩
  let v : Fin n := ⟨j.val-1,by omega⟩
  have uv : u≤v := by change i.val ≤ j.val-1; omega
  rcases lt_or_eq_of_le uv with lt|same
  · exact (width u).trans ((ordered u v lt).trans (width v))
  · change left u<right v
    rw [←same]
    exact width u

include width ordered in
theorem gap_intervals_disjoint :
    Pairwise (fun i j : Fin (n+1) =>
      Disjoint (Icc (gapStart a right i) (gapEnd b left i))
        (Icc (gapStart a right j) (gapEnd b left j))) := by
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt (gaps_ordered left right width ordered lt)) (hy.1.trans hx.2)
  · apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt (gaps_ordered left right width ordered gt)) (hx.1.trans hy.2)

include width ordered in
theorem gap_misses_hole (i : Fin (n+1)) (j : Fin n) {s : ℝ}
    (hs : s∈Icc (gapStart a right i) (gapEnd b left i)) : s∉Ioo (left j) (right j) := by
  intro hit
  by_cases ji : j.val < i.val
  · have ip : 0 < i.val := by omega
    let k : Fin n := ⟨i.val-1,by omega⟩
    have jk : j≤k := by change j.val ≤ i.val-1; omega
    have rr : right j≤right k := by
      rcases lt_or_eq_of_le jk with lt|same
      · exact ((ordered j k lt).trans (width k)).le
      · exact same ▸ le_rfl
    have lowerS : right k≤s := by simpa only [gapStart,dif_pos ip] using! hs.1
    exact (not_le_of_gt hit.2) (rr.trans lowerS)
  · have inn : i.val < n := by omega
    let k : Fin n := ⟨i.val,inn⟩
    have kj : k≤j := by change i.val ≤ j.val; omega
    have ll : left k≤left j := by
      rcases lt_or_eq_of_le kj with lt|same
      · exact ((width k).trans (ordered k j lt)).le
      · exact same ▸ le_rfl
    have upperS : s≤left k := by simpa only [gapEnd,dif_pos inn] using! hs.2
    exact (not_le_of_gt hit.1) (upperS.trans ll)

theorem exists_gap {s : ℝ} (hs : s∈Icc a b)
    (outside : ∀ j, s∉Ioo (left j) (right j)) :
    ∃ i : Fin (n+1), s∈Icc (gapStart a right i) (gapEnd b left i) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun j => right j≤s)
  by_cases nonempty : P.Nonempty
  · let j := P.max' nonempty
    have jP := P.max'_mem nonempty
    have sj : right j≤s := (Finset.mem_filter.mp jP).2
    refine ⟨j.succ,by simpa using! sj,?_⟩
    by_cases next : j.val+1<n
    · let k : Fin n := ⟨j.val+1,next⟩
      have notNext : ¬right k≤s := by
        intro rk
        have kP : k∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ k,rk⟩
        have kj := P.le_max' k kP
        have jk : j<k := by change j.val<j.val+1; omega
        exact (not_le_of_gt jk) kj
      have sk : s≤left k := le_of_not_gt (fun l => outside k ⟨l,lt_of_not_ge notNext⟩)
      simpa only [gapEnd,Fin.val_succ,dif_pos next] using! sk
    · simpa only [gapEnd,Fin.val_succ,dif_neg next] using! hs.2
  · refine ⟨0,by simpa using! hs.1,?_⟩
    by_cases positive : 0<n
    · let k : Fin n := ⟨0,positive⟩
      have notFirst : ¬right k≤s := by
        intro rk
        exact nonempty ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,rk⟩⟩
      have sk : s≤left k := le_of_not_gt (fun l => outside k ⟨l,lt_of_not_ge notFirst⟩)
      simpa only [gapEnd,Fin.val_zero,dif_pos positive] using! sk
    · simpa only [gapEnd,Fin.val_zero,dif_neg positive] using! hs.2

include ab lower width upper ordered in

theorem gap_union :
    (⋃ i : Fin (n+1), Icc (gapStart a right i) (gapEnd b left i)) =
      Icc a b \ ⋃ j : Fin n, Ioo (left j) (right j) := by
  ext s
  constructor
  · intro hit
    obtain ⟨i,si⟩ := mem_iUnion.mp hit
    have bounds := gap_bounds left right ab lower width upper ordered i
    refine ⟨⟨bounds.1.trans si.1,si.2.trans bounds.2.2⟩,?_⟩
    intro inside
    obtain ⟨j,sj⟩ := mem_iUnion.mp inside
    exact gap_misses_hole left right width ordered i j si sj
  · rintro ⟨hs,miss⟩
    obtain ⟨i,hi⟩ := exists_gap left right hs (fun j h => miss (mem_iUnion.mpr ⟨j,h⟩))
    exact mem_iUnion.mpr ⟨i,hi⟩

include ab lower width upper ordered in
theorem full_union :
    (⋃ i : Fin (n+1), Icc (gapStart a right i) (gapEnd b left i)) ∪
      (⋃ j : Fin n, Icc (left j) (right j)) = Icc a b := by
  rw [gap_union left right ab lower width upper ordered]
  ext s
  constructor
  · rintro (⟨hs,_⟩|inside)
    · exact hs
    · obtain ⟨j,sj⟩ := mem_iUnion.mp inside
      exact ⟨(lower j).le.trans sj.1,sj.2.trans (upper j).le⟩
  · intro hs
    by_cases hit : s∈⋃ j : Fin n, Ioo (left j) (right j)
    · obtain ⟨j,sj⟩ := mem_iUnion.mp hit
      exact Or.inr (mem_iUnion.mpr ⟨j,Ioo_subset_Icc_self sj⟩)
    · exact Or.inl ⟨hs,hit⟩

end
end Trefoil.Nondevelopable.IntervalPartition
