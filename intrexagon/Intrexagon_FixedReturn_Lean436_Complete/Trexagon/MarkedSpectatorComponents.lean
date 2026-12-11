import TrexagonCompat
import PhysicalCornerTransport
import RelativeEditedPersistence

namespace Trefoil.ResolvedSweep
open Set
noncomputable section
variable {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R)

theorem cut_order {i j : ℝ} (hi : i∈D.sites) (hj : j∈D.sites) (ij : i < j) :
    (D.cut i).2<(D.cut j).1 := by
  by_contra bad
  have ji : (D.cut j).1≤(D.cut i).2 := le_of_not_gt bad
  obtain ⟨_,li,ir,_⟩ := D.order i hi
  obtain ⟨_,lj,jr,_⟩ := D.order j hj
  let s := max (D.cut i).1 (D.cut j).1
  have insideI : s∈Icc (D.cut i).1 (D.cut i).2 :=
    ⟨le_max_left ..,max_le (li.trans ir).le ji⟩
  have insideJ : s∈Icc (D.cut j).1 (D.cut j).2 :=
    ⟨le_max_right ..,max_le ((li.trans ij).trans jr).le (lj.trans jr).le⟩
  exact Set.disjoint_left.mp (D.apart hi hj ij.ne)
    (D.localArc i hi ⟨s,insideI,rfl⟩) (D.localArc j hj ⟨s,insideJ,rfl⟩)

theorem editedSource_interval {l r : ℝ} (F : Finset ℝ)
    (subset : F⊆D.sites)
    (covers : ∀ i∈F,l≤(D.cut i).1 ∧ (D.cut i).2≤r)
    (off : ∀ i∈D.sites,i∉F → Disjoint (Icc l r) (Ioo (D.cut i).1 (D.cut i).2)) :
    D.editedSource '' Icc l r =
      K.curve '' {s∈Icc l r | ∀ i∈F,s∉Ioo (D.cut i).1 (D.cut i).2} ∪
        OneHole.Extraction.installedChords K F D.cut := by
  classical
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    by_cases changed : ∃ i∈D.sites,s∈Ioo (D.cut i).1 (D.cut i).2
    · obtain ⟨i,hi,inside⟩ := changed
      have used : i∈F := by
        by_contra no
        exact Set.disjoint_left.mp (off i hi no) hs inside
      have positive : 0<(D.cut i).2-(D.cut i).1 :=
        sub_pos.mpr ((D.order i hi).2.1.trans (D.order i hi).2.2.1)
      refine Or.inr (mem_iUnion₂.mpr ⟨i,used,_,?_,(D.editedSource_cut hi (Ioo_subset_Icc_self inside)).symm⟩)
      exact ⟨div_nonneg (sub_nonneg.mpr inside.1.le) positive.le,
        (div_le_one positive).mpr (sub_le_sub_right inside.2.le _)⟩
    · push_neg at changed
      exact Or.inl ⟨s,⟨hs,fun i hi => changed i (subset hi)⟩,(D.editedSource_retained changed).symm⟩
  · rintro (⟨s,⟨hs,kept⟩,rfl⟩|chordPart)
    · refine ⟨s,hs,D.editedSource_retained ?_⟩
      intro i hi inside
      by_cases used : i∈F
      · exact kept i used inside
      · exact Set.disjoint_left.mp (off i hi used) hs inside
    · obtain ⟨i,hi,u,hu,rfl⟩ := mem_iUnion₂.mp chordPart
      have actual := subset hi
      obtain ⟨_,li,ir,_⟩ := D.order i actual
      have cutOrder := li.trans ir
      let s := (D.cut i).1+u*((D.cut i).2-(D.cut i).1)
      have inside : s∈Icc (D.cut i).1 (D.cut i).2 := by
        constructor
        · exact le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr cutOrder.le))
        · dsimp [s]
          nlinarith [mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr cutOrder.le)]
      have frac : (s-(D.cut i).1)/((D.cut i).2-(D.cut i).1)=u := by
        dsimp [s]; field_simp [(sub_pos.mpr cutOrder).ne'] <;> ring
      exact ⟨s,⟨(covers i hi).1.trans inside.1,inside.2.trans (covers i hi).2⟩,
        (D.editedSource_cut actual inside).trans (congrArg (edge _ _) frac)⟩

theorem editedSource_early {i : ℝ} (hi : i∈D.sites) :
    D.editedSource '' Icc a (D.cut i).1 =
      K.curve '' {s∈Icc a (D.cut i).1 |
        ∀ j∈D.sites.filter (fun j => j < i),s∉Ioo (D.cut j).1 (D.cut j).2} ∪
      OneHole.Extraction.installedChords K (D.sites.filter (fun j => j < i)) D.cut := by
  classical
  apply D.editedSource_interval
  · exact Finset.filter_subset ..
  · intro j hj
    obtain ⟨actual,earlier⟩ := Finset.mem_filter.mp hj
    exact ⟨(D.order j actual).1.le,(D.cut_order actual hi earlier).le⟩
  · intro j hj unused
    have later : i≤j := le_of_not_gt (fun h => unused (Finset.mem_filter.mpr ⟨hj,h⟩))
    apply Set.disjoint_left.mpr
    intro s hs inside
    rcases later.eq_or_lt with equal|strict
    · subst j
      exact (not_lt_of_ge hs.2) inside.1
    · have outside := (D.cut_order hi hj strict)
      obtain ⟨_,li,ir,_⟩ := D.order i hi
      exact (not_lt_of_ge hs.2) (((li.trans ir).trans outside).trans inside.1)

theorem editedSource_late {i s : ℝ} (hi : i∈D.sites) (ls : L≤s) :
    D.editedSource '' Icc (D.cut i).2 s =
      K.curve '' {u∈Icc (D.cut i).2 s |
        ∀ j∈D.sites.filter (fun j => i < j),u∉Ioo (D.cut j).1 (D.cut j).2} ∪
      OneHole.Extraction.installedChords K (D.sites.filter (fun j => i < j)) D.cut := by
  classical
  apply D.editedSource_interval
  · exact Finset.filter_subset ..
  · intro j hj
    obtain ⟨actual,later⟩ := Finset.mem_filter.mp hj
    exact ⟨(D.cut_order hi actual later).le,(D.order j actual).2.2.2.le.trans ls⟩
  · intro j hj unused
    have earlier : j ≤ i := le_of_not_gt (fun h => unused (Finset.mem_filter.mpr ⟨hj,h⟩))
    apply Set.disjoint_left.mpr
    intro u hu inside
    rcases earlier.eq_or_lt with equal|strict
    · subst j
      exact (not_lt_of_ge hu.1) inside.2
    · have outside := D.cut_order hj hi strict
      obtain ⟨_,li,ir,_⟩ := D.order i hi
      exact (not_lt_of_ge hu.1) (inside.2.trans (outside.trans (li.trans ir)))

end
end Trefoil.ResolvedSweep

namespace Trefoil.Tangle.MarkedCrossingChart
open Set
noncomputable section
variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

theorem early_natural_loop :
    E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
      returnEdge K E.a (E.D.cut C.i).1 =
    multiShortcut K E.a (E.D.cut C.i).1 (E.D.sites.filter (fun j => j < C.i)) E.D.cut := by
  classical
  rw [E.D.editedSource_early C.site]
  ext x
  change (_ ∨ _) ∨ _ ↔ (_ ∨ _) ∨ _
  tauto

theorem late_natural_loop :
    E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪
      returnEdge K (E.D.cut C.i).2 E.b =
    multiShortcut K (E.D.cut C.i).2 E.b (E.D.sites.filter (fun j => C.i < j)) E.D.cut := by
  classical
  rw [E.D.editedSource_late C.site (E.times.2.1.trans E.times.2.2.1).le]
  ext x
  change (_ ∨ _) ∨ _ ↔ (_ ∨ _) ∨ _
  tauto

end
end Trefoil.Tangle.MarkedCrossingChart
