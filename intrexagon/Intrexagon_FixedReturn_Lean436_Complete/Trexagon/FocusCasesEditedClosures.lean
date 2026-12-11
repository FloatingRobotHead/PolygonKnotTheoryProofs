import TrexagonCompat
import AlternateWallParametrization
import EndpointBall

namespace Trefoil.ResolvedSweep
open Set
noncomputable section

variable {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R)

theorem cut_interval_order {i j : ℝ} (hi : i∈D.sites) (hj : j∈D.sites) (ij : i < j) :
    (D.cut i).2<(D.cut j).1 := by
  by_contra no
  have ji : (D.cut j).1≤(D.cut i).2 := le_of_not_gt no
  let x := max (D.cut i).1 (D.cut j).1
  have left : x∈Icc (D.cut i).1 (D.cut i).2 :=
    ⟨le_max_left ..,max_le ((D.order i hi).2.1.trans (D.order i hi).2.2.1).le ji⟩
  have right : x∈Icc (D.cut j).1 (D.cut j).2 :=
    ⟨le_max_right ..,max_le ((D.order i hi).2.1.trans (ij.trans (D.order j hj).2.2.1)).le
      ((D.order j hj).2.1.trans (D.order j hj).2.2.1).le⟩
  exact disjoint_left.mp (D.apart hi hj ij.ne) (D.localArc i hi ⟨x,left,rfl⟩)
    (D.localArc j hj ⟨x,right,rfl⟩)

theorem editedSource_image_subset_cuts {u v : ℝ} (F : Finset ℝ) (subset : F⊆D.sites)
    (inside : ∀ i∈F, u≤(D.cut i).1 ∧ (D.cut i).2≤v)
    (outside : ∀ i∈D.sites, i∉F → Disjoint (Icc u v) (Ioo (D.cut i).1 (D.cut i).2)) :
    D.editedSource '' Icc u v =
      K.curve '' {t∈Icc u v | ∀ i∈F, t∉Ioo (D.cut i).1 (D.cut i).2} ∪
        ⋃ i∈(F : Set ℝ), cutEdge K (D.cut i) := by
  classical
  have frac {i t : ℝ} (ht : t∈Ioo (D.cut i).1 (D.cut i).2) :
      (t-(D.cut i).1)/((D.cut i).2-(D.cut i).1)∈Icc (0:ℝ) 1 := by
    have pos := sub_pos.mpr (ht.1.trans ht.2)
    exact ⟨(div_pos (sub_pos.mpr ht.1) pos).le,
      ((div_lt_one pos).mpr (sub_lt_sub_right ht.2 _)).le⟩
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases deleted : ∃ i∈D.sites, t∈Ioo (D.cut i).1 (D.cut i).2
    · obtain ⟨i,hi,cut⟩ := deleted
      have used : i∈F := by
        by_contra unused
        exact disjoint_left.mp (outside i hi unused) ht cut
      exact Or.inr (mem_iUnion₂.mpr ⟨i,used,_,frac cut,
        (D.editedSource_cut hi (Ioo_subset_Icc_self cut)).symm⟩)
    · push_neg at deleted
      exact Or.inl ⟨t,⟨ht,fun i hi => deleted i (subset hi)⟩,(D.editedSource_retained deleted).symm⟩
  · rintro (⟨t,⟨ht,kept⟩,rfl⟩|cut)
    · refine ⟨t,ht,D.editedSource_retained ?_⟩
      intro i hi inCut
      by_cases used : i∈F
      · exact kept i used inCut
      · exact disjoint_left.mp (outside i hi used) ht inCut
    · obtain ⟨i,hi,k,hk,rfl⟩ := mem_iUnion₂.mp cut
      have order := D.order i (subset hi)
      have lr := order.2.1.trans order.2.2.1
      let t := (D.cut i).1+k*((D.cut i).2-(D.cut i).1)
      have tin : t∈Icc (D.cut i).1 (D.cut i).2 := by
        dsimp [t]
        constructor
        · exact le_add_of_nonneg_right (mul_nonneg hk.1 (sub_nonneg.mpr lr.le))
        · linarith only [mul_le_of_le_one_left (sub_nonneg.mpr lr.le) hk.2]
      have fraction : (t-(D.cut i).1)/((D.cut i).2-(D.cut i).1)=k := by
        dsimp [t]
        field_simp [(sub_pos.mpr lr).ne'] <;> ring
      exact ⟨t,⟨(inside i hi).1.trans tin.1,tin.2.trans (inside i hi).2⟩,
        (D.editedSource_cut (subset hi) tin).trans (congrArg (edge _ _) fraction)⟩

noncomputable def earlierSites (i : ℝ) : Finset ℝ := D.sites.filter (fun j => j < i)

noncomputable def laterSites (i : ℝ) : Finset ℝ := D.sites.filter (fun j => i < j)

theorem earlierSites_cut_bounds {i : ℝ} (hi : i∈D.sites) :
    ∀ j∈D.earlierSites i, a<(D.cut j).1 ∧ (D.cut j).2<(D.cut i).1 := by
  intro j hj
  obtain ⟨jD,ji⟩ := Finset.mem_filter.mp hj
  exact ⟨(D.order j jD).1,D.cut_interval_order jD hi ji⟩

theorem laterSites_cut_bounds {i : ℝ} (hi : i∈D.sites) {b : ℝ} (Lb : L≤b) :
    ∀ j∈D.laterSites i, (D.cut i).2<(D.cut j).1 ∧ (D.cut j).2<b := by
  intro j hj
  obtain ⟨jD,ij⟩ := Finset.mem_filter.mp hj
  exact ⟨D.cut_interval_order hi jD ij,(D.order j jD).2.2.2.trans_le Lb⟩

theorem editedSource_early_image {i : ℝ} (hi : i∈D.sites) :
    D.editedSource '' Icc a (D.cut i).1 =
      K.curve '' {t∈Icc a (D.cut i).1 | ∀ j∈D.earlierSites i, t∉Ioo (D.cut j).1 (D.cut j).2} ∪
        ⋃ j∈(D.earlierSites i : Set ℝ), cutEdge K (D.cut j) := by
  apply D.editedSource_image_subset_cuts (D.earlierSites i) (Finset.filter_subset ..)
    (fun j hj => ⟨(D.earlierSites_cut_bounds hi j hj).1.le,(D.earlierSites_cut_bounds hi j hj).2.le⟩)
  intro j hj unused
  have order : i ≤ j := le_of_not_gt (fun h => unused (Finset.mem_filter.mpr ⟨hj,h⟩))
  have bound : (D.cut i).1≤(D.cut j).1 := by
    rcases order.eq_or_lt with same|less
    · subst j
      exact le_rfl
    · exact ((D.order i hi).2.1.trans ((D.order i hi).2.2.1.trans (D.cut_interval_order hi hj less))).le
  exact disjoint_left.mpr (fun _ ht hcut => not_lt_of_ge (ht.2.trans bound) hcut.1)

theorem editedSource_late_image {i : ℝ} (hi : i∈D.sites) {b : ℝ} (Lb : L≤b) :
    D.editedSource '' Icc (D.cut i).2 b =
      K.curve '' {t∈Icc (D.cut i).2 b | ∀ j∈D.laterSites i, t∉Ioo (D.cut j).1 (D.cut j).2} ∪
        ⋃ j∈(D.laterSites i : Set ℝ), cutEdge K (D.cut j) := by
  apply D.editedSource_image_subset_cuts (D.laterSites i) (Finset.filter_subset ..)
    (fun j hj => ⟨(D.laterSites_cut_bounds hi Lb j hj).1.le,(D.laterSites_cut_bounds hi Lb j hj).2.le⟩)
  intro j hj unused
  have order : j ≤ i := le_of_not_gt (fun h => unused (Finset.mem_filter.mpr ⟨hj,h⟩))
  have bound : (D.cut j).2≤(D.cut i).2 := by
    rcases order.eq_or_lt with same|less
    · subst j
      exact le_rfl
    · exact ((D.cut_interval_order hj hi less).trans ((D.order i hi).2.1.trans (D.order i hi).2.2.1)).le
  exact disjoint_left.mpr (fun _ ht hcut => not_lt_of_ge (bound.trans ht.1) hcut.2)

theorem early_closed_editedSource {i : ℝ} (hi : i∈D.sites) :
    D.editedSource '' Icc a (D.cut i).1 ∪
      edge (K.curve a) (K.curve (D.cut i).1) '' Icc 0 1 =
        multiShortcut K a (D.cut i).1 (D.earlierSites i) D.cut := by
  rw [D.editedSource_early_image hi]
  have reverse := EndpointBall.revClosedSegment (K.curve a) (K.curve (D.cut i).1)
  rw [reverse]
  unfold multiShortcut cutExterior returnEdge
  rw [union_right_comm]

theorem late_closed_editedSource {i : ℝ} (hi : i∈D.sites) {b : ℝ} (Lb : L≤b) :
    D.editedSource '' Icc (D.cut i).2 b ∪
      edge (K.curve b) (K.curve (D.cut i).2) '' Icc 0 1 =
        multiShortcut K (D.cut i).2 b (D.laterSites i) D.cut := by
  rw [D.editedSource_late_image hi Lb]
  unfold multiShortcut cutExterior returnEdge
  rw [union_right_comm]

end
end Trefoil.ResolvedSweep
