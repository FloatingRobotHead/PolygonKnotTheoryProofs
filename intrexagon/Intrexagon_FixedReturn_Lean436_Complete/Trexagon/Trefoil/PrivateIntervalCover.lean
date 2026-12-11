import TrexagonCompat
import NondevelopableIntervalPartition

namespace Trefoil.Nondevelopable.IntervalPartition
open Set
noncomputable section
variable {n : ℕ} {a d : ℝ} (lo hi : Fin n → ℝ)
variable (ad : a < d) (low : ∀ j, a < lo j) (width : ∀ j, lo j < hi j)
variable (upper : ∀ j, hi j < d) (order : ∀ j k, j < k → hi j < lo k)

noncomputable def gapSide (i : Fin n) (k : Fin (n+1)) := decide (i.val < k.val)
noncomputable def holeSide (i j : Fin n) := decide (i < j)
noncomputable def sideInterval (b : Bool) (a c d : ℝ) := if b then Icc c d else Icc a c

include width order in
theorem gap_position (i : Fin n) (k : Fin (n+1)) :
    (gapSide i k=false → gapEnd d lo k ≤ lo i) ∧ (gapSide i k=true → hi i ≤ gapStart a hi k) := by
  constructor
  · intro h
    have le : k.val ≤ i.val := by simpa [gapSide] using! h
    have valid : k.val < n := le.trans_lt i.isLt
    rw [gapEnd,dif_pos valid]
    let j : Fin n := ⟨k.val,valid⟩
    have ji : j ≤ i := le
    rcases lt_or_eq_of_le ji with lt|eq
    · exact ((width j).trans (order j i lt)).le
    · exact congrArg lo eq |>.le
  · intro h
    have lt : i.val < k.val := by simpa [gapSide] using! h
    have pos : 0 < k.val := by omega
    let j : Fin n := ⟨k.val-1,by omega⟩
    have ij : i ≤ j := by change i.val ≤ k.val-1; omega
    rw [gapStart,dif_pos pos]
    rcases lt_or_eq_of_le ij with lt|eq
    · exact ((order i j lt).trans (width j)).le
    · exact congrArg hi eq |>.le

include ad low width upper order in

theorem side_cover (i : Fin n) {c : ℝ} (split : c∈Ioo (lo i) (hi i)) (b : Bool) :
    sideInterval b a c d =
      ((⋃ (k : Fin (n+1)) (_ : gapSide i k=b), Icc (gapStart a hi k) (gapEnd d lo k)) ∪
       (⋃ (j : Fin n) (_ : j≠i ∧ holeSide i j=b), Icc (lo j) (hi j))) ∪
       sideInterval b (lo i) c (hi i) := by
  have ac := (low i).trans split.1
  have cd := split.2.trans (upper i)
  have gaps := gap_bounds lo hi ad low width upper order
  have atGap := gap_position (a:=a) (d:=d) lo hi width order i
  have all := full_union lo hi ad low width upper order
  ext x
  cases b
  · change x∈Icc a c ↔ _
    constructor
    · intro hx
      have full : x∈Icc a d := ⟨hx.1,hx.2.trans cd.le⟩
      rw [←all] at full
      rcases full with g|h
      · obtain ⟨k,hk⟩ := mem_iUnion.mp g
        apply Or.inl (Or.inl (mem_iUnion₂.mpr ⟨k,?_,hk⟩))
        cases e : gapSide i k
        · rfl
        · exfalso
          exact (not_lt_of_ge hx.2) (split.2.trans_le (((atGap k).2 e).trans hk.1))
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        rcases lt_trichotomy j i with lt|rfl|gt
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j,⟨lt.ne,by simp [holeSide,lt.asymm]⟩,hj⟩))
        · exact Or.inr ⟨hj.1,hx.2⟩
        · exact False.elim ((not_lt_of_ge hx.2) ((split.2.trans (order i j gt)).trans_le hj.1))
    · rintro ((g|h)|cap)
      · obtain ⟨k,eq,hk⟩ := mem_iUnion₂.mp g
        exact ⟨(gaps k).1.trans hk.1,hk.2.trans (((atGap k).1 eq).trans split.1.le)⟩
      · obtain ⟨j,⟨ne,eq⟩,hj⟩ := mem_iUnion₂.mp h
        have ji : j < i := lt_of_le_of_ne (by simpa [holeSide] using! eq) ne
        exact ⟨(low j).le.trans hj.1,hj.2.trans ((order j i ji).le.trans split.1.le)⟩
      · exact ⟨(low i).le.trans cap.1,cap.2⟩
  · change x∈Icc c d ↔ _
    constructor
    · intro hx
      have full : x∈Icc a d := ⟨ac.le.trans hx.1,hx.2⟩
      rw [←all] at full
      rcases full with g|h
      · obtain ⟨k,hk⟩ := mem_iUnion.mp g
        apply Or.inl (Or.inl (mem_iUnion₂.mpr ⟨k,?_,hk⟩))
        cases e : gapSide i k
        · exfalso
          exact (not_lt_of_ge hx.1) ((hk.2.trans ((atGap k).1 e)).trans_lt split.1)
        · rfl
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        rcases lt_trichotomy j i with lt|rfl|gt
        · exact False.elim ((not_lt_of_ge hx.1) ((hj.2.trans (order j i lt).le).trans_lt split.1))
        · exact Or.inr ⟨hx.1,hj.2⟩
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j,⟨gt.ne',by simp [holeSide,gt]⟩,hj⟩))
    · rintro ((g|h)|cap)
      · obtain ⟨k,eq,hk⟩ := mem_iUnion₂.mp g
        exact ⟨(split.2.le.trans ((atGap k).2 eq)).trans hk.1,hk.2.trans (gaps k).2.2⟩
      · obtain ⟨j,⟨_,eq⟩,hj⟩ := mem_iUnion₂.mp h
        have ij : i < j := by simpa [holeSide] using! eq
        exact ⟨(split.2.le.trans (order i j ij).le).trans hj.1,hj.2.trans (upper j).le⟩
      · exact ⟨cap.1,cap.2.trans (upper i).le⟩

theorem two_side_images {X : Type*} (i : Fin n) (a d : ℝ) (c : Bool → ℝ)
    (l r : Bool → Fin n → ℝ) (f : Bool → ℝ → X)
    (ad : a < d) (low : ∀ b j, a < l b j) (width : ∀ b j, l b j < r b j)
    (upper : ∀ b j, r b j < d) (ord : ∀ b j k, j < k → r b j < l b k)
    (inside : ∀ b, c b∈Ioo (l b i) (r b i)) :
    (⋃ b : Bool, f b '' sideInterval b a (c b) d) =
      ((⋃ k, let b := gapSide i k
             f b '' Icc (gapStart a (r b) k) (gapEnd d (l b) k)) ∪
       (⋃ (j : Fin n) (_ : j≠i), let b := holeSide i j
             f b '' Icc (l b j) (r b j))) ∪
       (⋃ b : Bool, f b '' sideInterval b (l b i) (c b) (r b i)) := by
  simp_rw [fun b => side_cover (l b) (r b) ad (low b) (width b) (upper b) (ord b) i (inside b) b,
    image_union,image_iUnion]
  ext x
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨b,((⟨k,e,h⟩|⟨j,⟨ne,e⟩,h⟩)|h)⟩
    · exact Or.inl (Or.inl ⟨k,e.symm ▸ h⟩)
    · exact Or.inl (Or.inr ⟨j,ne,e.symm ▸ h⟩)
    · exact Or.inr ⟨b,h⟩
  · rintro ((⟨k,h⟩|⟨j,ne,h⟩)|⟨b,h⟩)
    · exact ⟨_,Or.inl (Or.inl ⟨k,rfl,h⟩)⟩
    · exact ⟨_,Or.inl (Or.inr ⟨j,⟨ne,rfl⟩,h⟩)⟩
    · exact ⟨b,Or.inr h⟩

end
end Trefoil.Nondevelopable.IntervalPartition
