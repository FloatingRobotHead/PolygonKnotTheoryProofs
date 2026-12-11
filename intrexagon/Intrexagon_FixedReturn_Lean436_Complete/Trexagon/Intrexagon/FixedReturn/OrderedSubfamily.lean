import Intrexagon.FixedReturn.OrderedChords
import Mathlib.Data.Finset.Sort

/-!
# Keeping a source-ordered subfamily of chord replacements

A selected finite subset keeps its original chords. Every omitted window
is restored to its original curve arc. Sorting the selected indices gives
an actual `OrderedWindows` family, and its completed trace is exactly this
mixed trace. All statements are set identities or source-order facts; no
ambient equivalence is inferred from a set decomposition.
-/

namespace Trefoil.FixedReturn
open Set
noncomputable section

namespace OrderedWindows
variable {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)

/-- Keep exactly the selected original windows, in their original order. -/
def subfamily (S : Finset (Fin n)) : OrderedWindows a f S.card where
  left j := W.left (S.orderEmbOfFin rfl j)
  right j := W.right (S.orderEmbOfFin rfl j)
  order j := W.order (S.orderEmbOfFin rfl j)
  separated i j ij := W.separated (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)
    ((S.orderEmbOfFin rfl).strictMono ij)

@[simp] theorem subfamily_left (S : Finset (Fin n)) (j : Fin S.card) :
    (W.subfamily S).left j = W.left (S.orderEmbOfFin rfl j) := rfl

@[simp] theorem subfamily_right (S : Finset (Fin n)) (j : Fin S.card) :
    (W.subfamily S).right j = W.right (S.orderEmbOfFin rfl j) := rfl

/-- Site metadata is inherited with the same original endpoints. -/
theorem subfamily_metadata (S : Finset (Fin n)) {P : Fin n → ℝ → ℝ → Prop}
    (all : ∀ i ∈ S, P i (W.left i) (W.right i)) (j : Fin S.card) :
    P (S.orderEmbOfFin rfl j) ((W.subfamily S).left j) ((W.subfamily S).right j) :=
  all _ (S.orderEmbOfFin_mem rfl j)

/-- The full original exterior, selected chords, and restored omitted arcs. -/
def mixedTrace (g : ℝ → Space) (S : Finset (Fin n)) : Set Space :=
  (g '' W.retainedParams n ∪ chordTrace g a f) ∪
    ⋃ i : Fin n, if i ∈ S then chordTrace g (W.left i) (W.right i)
      else g '' Icc (W.left i) (W.right i)

/-- Isolate any one window while leaving all other chosen pieces fixed. -/
theorem mixedTrace_decomposition (g : ℝ → Space) (S : Finset (Fin n)) (i : Fin n) :
    W.mixedTrace g S =
      ((g '' W.retainedParams n ∪ chordTrace g a f) ∪
        ⋃ j : Fin n, ⋃ (_ : j ≠ i), if j ∈ S then chordTrace g (W.left j) (W.right j)
          else g '' Icc (W.left j) (W.right j)) ∪
      (if i ∈ S then chordTrace g (W.left i) (W.right i)
        else g '' Icc (W.left i) (W.right i)) := by
  ext x
  constructor
  · rintro (base | chosen)
    · exact Or.inl (Or.inl base)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp chosen
      by_cases same : j = i
      · exact Or.inr (same ▸ hj)
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j,same,hj⟩))
  · rintro ((base | other) | chosen)
    · exact Or.inl base
    · obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp other
      exact Or.inr (mem_iUnion.mpr ⟨j,hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,chosen⟩)

/-- A closed source window does not enter any different open window. -/
theorem closed_window_avoids_other_open {i j : Fin n} (different : i ≠ j)
    {x : ℝ} (hx : x ∈ Icc (W.left i) (W.right i)) :
    x ∉ Ioo (W.left j) (W.right j) := by
  intro hit
  rcases lt_or_gt_of_ne different with before | after
  · exact not_lt_of_ge (hx.2.trans (W.separated i j before)) hit.1
  · exact not_lt_of_ge ((W.separated j i after).trans hx.1) hit.2

/-- The selected subfamily removes precisely the selected open intervals. -/
theorem subfamily_retainedParams_all (S : Finset (Fin n)) :
    (W.subfamily S).retainedParams S.card =
      {x ∈ Icc a f | ∀ i ∈ S, x ∉ Ioo (W.left i) (W.right i)} := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro i hi
    have hr : i ∈ range (S.orderEmbOfFin rfl) :=
      (S.range_orderEmbOfFin rfl).symm ▸ hi
    obtain ⟨j,rfl⟩ := hr
    exact hx.2 j j.isLt
  · intro hx
    exact ⟨hx.1,fun j _ => hx.2 _ (S.orderEmbOfFin_mem rfl j)⟩

/-- The selected completed chords are exactly the selected original chords. -/
theorem subfamily_previousChords_all (g : ℝ → Space) (S : Finset (Fin n)) :
    (W.subfamily S).previousChords g S.card =
      ⋃ i : Fin n, ⋃ (_ : i ∈ S), chordTrace g (W.left i) (W.right i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,hit⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨S.orderEmbOfFin rfl j,S.orderEmbOfFin_mem rfl j,hit⟩
  · intro hx
    obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp hx
    have hr : i ∈ range (S.orderEmbOfFin rfl) :=
      (S.range_orderEmbOfFin rfl).symm ▸ hi
    obtain ⟨j,rfl⟩ := hr
    exact mem_iUnion₂.mpr ⟨j,j.isLt,hit⟩

/-- Restoring the omitted closed windows gives exactly the retained
parameters of the selected family, including every shared endpoint. -/
theorem selected_retained_decomposition (S : Finset (Fin n)) :
    {x ∈ Icc a f | ∀ i ∈ S, x ∉ Ioo (W.left i) (W.right i)} =
      W.retainedParams n ∪
        ⋃ i : Fin n, ⋃ (_ : i ∉ S), Icc (W.left i) (W.right i) := by
  ext x
  constructor
  · intro hx
    by_cases all : ∀ i : Fin n, x ∉ Ioo (W.left i) (W.right i)
    · exact Or.inl ⟨hx.1,fun i _ => all i⟩
    · obtain ⟨i,inside⟩ := not_forall.mp all
      have hit : x ∈ Ioo (W.left i) (W.right i) := not_not.mp inside
      have omitted : i ∉ S := fun selected => hx.2 i selected hit
      exact Or.inr (mem_iUnion₂.mpr ⟨i,omitted,Ioo_subset_Icc_self hit⟩)
  · rintro (kept | restored)
    · exact ⟨kept.1,fun i _ => kept.2 i i.isLt⟩
    · obtain ⟨i,omitted,inside⟩ := mem_iUnion₂.mp restored
      refine ⟨⟨(W.order i).1.le.trans inside.1,
        inside.2.trans (W.order i).2.2.le⟩,?_⟩
      intro j selected
      have different : i ≠ j := by
        intro eq
        subst j
        exact omitted selected
      exact W.closed_window_avoids_other_open different inside

/-- The completed selected family has exactly the stated mixed trace. -/
theorem subfamily_prefix_all (g : ℝ → Space) (S : Finset (Fin n)) :
    (W.subfamily S).prefixTrace g S.card = W.mixedTrace g S := by
  rw [prefixTrace,W.subfamily_retainedParams_all,W.subfamily_previousChords_all,
    W.selected_retained_decomposition,image_union]
  ext x
  constructor
  · rintro (((kept | restored) | inserted) | ret)
    · exact Or.inl (Or.inl kept)
    · obtain ⟨s,hs,eq⟩ := restored
      obtain ⟨i,omitted,inside⟩ := mem_iUnion₂.mp hs
      exact Or.inr (mem_iUnion.mpr ⟨i,by
        simpa only [ite_eq_right omitted] using (show x ∈ g '' Icc (W.left i) (W.right i) from
          ⟨s,inside,eq⟩)⟩)
    · obtain ⟨i,selected,hit⟩ := mem_iUnion₂.mp inserted
      exact Or.inr (mem_iUnion.mpr ⟨i,by simpa only [ite_eq_left selected] using hit⟩)
    · exact Or.inl (Or.inr ret)
  · rintro ((kept | ret) | chosen)
    · exact Or.inl (Or.inl (Or.inl kept))
    · exact Or.inr ret
    · obtain ⟨i,hit⟩ := mem_iUnion.mp chosen
      by_cases selected : i ∈ S
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr
          ⟨i,selected,by simpa only [ite_eq_left selected] using hit⟩))
      · have original : x ∈ g '' Icc (W.left i) (W.right i) := by
          simpa only [ite_eq_right selected] using hit
        obtain ⟨s,hs,eq⟩ := original
        exact Or.inl (Or.inl (Or.inr
          ⟨s,mem_iUnion₂.mpr ⟨i,selected,hs⟩,eq⟩))

/-- The initial trace is independent of which windows will be selected. -/
theorem subfamily_prefix_zero (g : ℝ → Space) (S : Finset (Fin n)) :
    (W.subfamily S).prefixTrace g 0 = W.prefixTrace g 0 := by
  simp only [prefixTrace_zero]

/-- With no selected chords, all original arcs are restored. -/
@[simp] theorem mixedTrace_empty (g : ℝ → Space) :
    W.mixedTrace g ∅ = W.prefixTrace g 0 := by
  rw [← W.subfamily_prefix_all g ∅]
  simpa only [Finset.card_empty] using W.subfamily_prefix_zero g ∅

/-- At the full prefix the index bound contributes every original chord. -/
theorem previousChords_full (g : ℝ → Space) :
    W.previousChords g n = ⋃ i : Fin n, chordTrace g (W.left i) (W.right i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hit⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i,hit⟩
  · intro hx
    obtain ⟨i,hit⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨i,i.isLt,hit⟩

/-- Keeping every chord gives the original fully edited trace. -/
@[simp] theorem mixedTrace_univ (g : ℝ → Space) :
    W.mixedTrace g Finset.univ = W.prefixTrace g n := by
  rw [mixedTrace,prefixTrace,W.previousChords_full]
  simp only [Finset.mem_univ,ite_true]
  exact union_right_comm _ _ _

end OrderedWindows
end
end Trefoil.FixedReturn
