import TrexagonCompat
import InscribedTrefoilWithHole

namespace Trefoil.ResolvedSweep
open Set
noncomputable section
variable {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R)

private noncomputable def clampCut (c : ℝ × ℝ) (t : ℝ) := max c.1 (min c.2 t)
private noncomputable def fraction (c : ℝ × ℝ) (t : ℝ) := (t - c.1)/(c.2 - c.1)
private noncomputable def correction (c : ℝ × ℝ) (t : ℝ) : Space :=
  let u := clampCut c t
  edge (K.curve c.1) (K.curve c.2) (fraction c u) - K.curve u

noncomputable def editedSource (t : ℝ) := K.curve t + ∑ i ∈ D.sites, correction (K:=K) (D.cut i) t

theorem editedSource_continuous : Continuous D.editedSource := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  unfold editedSource correction clampCut fraction edge
  fun_prop

private theorem correction_eq_zero {c : ℝ × ℝ} (lr : c.1<c.2) {t : ℝ}
    (outside : t ∉ Ioo c.1 c.2) : correction (K:=K) c t = 0 := by
  by_cases low : t ≤ c.1
  · simp [correction,clampCut,min_eq_right (low.trans lr.le),max_eq_left low,fraction,edge]
  · have high : c.2 ≤ t := le_of_not_gt (fun h => outside ⟨lt_of_not_ge low,h⟩)
    simp [correction,clampCut,min_eq_left high,max_eq_right lr.le,fraction,edge,(sub_ne_zero.mpr lr.ne')]

theorem editedSource_retained {t : ℝ} (kept : ∀ i ∈ D.sites, t ∉ Ioo (D.cut i).1 (D.cut i).2) :
    D.editedSource t = K.curve t := by
  have all (i : ℝ) (hi : i ∈ D.sites) := correction_eq_zero (K:=K)
    ((D.order i hi).2.1.trans (D.order i hi).2.2.1) (kept i hi)
  simp [editedSource,Finset.sum_eq_zero all]

theorem editedSource_cut {i : ℝ} (hi : i ∈ D.sites) {t : ℝ} (ht : t ∈ Icc (D.cut i).1 (D.cut i).2) :
    D.editedSource t = edge (K.curve (D.cut i).1) (K.curve (D.cut i).2)
      ((t-(D.cut i).1)/((D.cut i).2-(D.cut i).1)) := by
  have no (j : ℝ) (hj : j ∈ D.sites) (ji : j ≠ i) : correction (K:=K) (D.cut j) t = 0 := by
    apply correction_eq_zero ((D.order j hj).2.1.trans (D.order j hj).2.2.1)
    intro h
    exact Set.disjoint_left.mp (D.apart hi hj ji.symm) (D.localArc i hi ⟨t,ht,rfl⟩)
      (D.localArc j hj ⟨t,Ioo_subset_Icc_self h,rfl⟩)
  rw [editedSource,Finset.sum_eq_single_of_mem i hi no]
  simp only [correction,clampCut,min_eq_right ht.2,max_eq_right ht.1,fraction]
  abel

private theorem fraction_mem {c : ℝ × ℝ} {t : ℝ} (ht : t ∈ Ioo c.1 c.2) :
    fraction c t ∈ Ioo (0:ℝ) 1 := by
  have pos := sub_pos.mpr (ht.1.trans ht.2)
  exact ⟨div_pos (sub_pos.mpr ht.1) pos,(div_lt_one pos).mpr (sub_lt_sub_right ht.2 _)⟩

private theorem edge_inj {p q : Space} (pq : q ≠ p) : Function.Injective (edge p q) := by
  intro x y eq
  have zero : (x-y) • (q-p) = 0 := by
    calc
      _ = edge p q x - edge p q y := by unfold edge; module
      _ = 0 := sub_eq_zero.mpr eq
  exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr pq))

theorem editedSource_injOn (ha : a∈Ico 0 1) (Ra : R<a+1) {s : ℝ} (hs : s∈Icc L R) :
    InjOn D.editedSource (Icc a s) := by
  classical
  have sR := hs.2
  have apartKept {i x y : ℝ} (hi : i∈D.sites) (hx : x∈Ioo (D.cut i).1 (D.cut i).2)
      (hy : y∈Icc a s) (kept : ∀ j∈D.sites, y∉Ioo (D.cut j).1 (D.cut j).2) :
      D.editedSource x ≠ D.editedSource y := by
    rw [D.editedSource_cut hi (Ioo_subset_Icc_self hx),D.editedSource_retained kept]
    intro eq
    apply Set.disjoint_left.mp (D.clear i hi) ⟨_,fraction_mem hx,eq⟩
    rcases le_or_gt y (D.cut i).1 with h|h
    · exact Or.inl ⟨y,⟨hy.1,h⟩,rfl⟩
    · exact Or.inr ⟨y,⟨le_of_not_gt (fun h' => kept i hi ⟨h,h'⟩),hy.2.trans sR⟩,rfl⟩
  intro x hx y hy eq
  by_cases cutX : ∃ i∈D.sites, x∈Ioo (D.cut i).1 (D.cut i).2
  · obtain ⟨i,hi,xi⟩ := cutX
    by_cases cutY : ∃ j∈D.sites, y∈Ioo (D.cut j).1 (D.cut j).2
    · obtain ⟨j,hj,yj⟩ := cutY
      rw [D.editedSource_cut hi (Ioo_subset_Icc_self xi),D.editedSource_cut hj (Ioo_subset_Icc_self yj)] at eq
      by_cases same : j=i
      · subst j
        obtain ⟨al,li,ir,rL⟩ := D.order i hi
        have rightTurn : (D.cut i).2 < a+1 := rL.trans_le hs.1 |>.trans_le sR |>.trans Ra
        have distinct := distinct_in_turn K ha al.le (li.trans ir) rightTurn
        have u := edge_inj distinct eq
        exact sub_left_inj.mp ((div_left_inj' (sub_ne_zero.mpr (li.trans ir).ne')).mp u)
      · exact (Set.disjoint_left.mp (D.apart hi hj (Ne.symm same))
          (D.localEdge i hi ⟨_,Ioo_subset_Icc_self (fraction_mem xi),eq⟩)
          (D.localEdge j hj ⟨_,Ioo_subset_Icc_self (fraction_mem yj),rfl⟩)).elim
    · push_neg at cutY; exact (apartKept hi xi hy cutY eq).elim
  · push_neg at cutX
    by_cases cutY : ∃ j∈D.sites, y∈Ioo (D.cut j).1 (D.cut j).2
    · obtain ⟨j,hj,yj⟩ := cutY
      exact (apartKept hj yj hx cutX eq.symm).elim
    · push_neg at cutY
      rw [D.editedSource_retained cutX,D.editedSource_retained cutY] at eq
      rcases lt_trichotomy x y with h|h|h
      · exact (distinct_in_turn K ha hx.1 h ((hy.2.trans sR).trans_lt Ra) eq.symm).elim
      · exact h
      · exact (distinct_in_turn K ha hy.1 h ((hx.2.trans sR).trans_lt Ra) eq).elim

theorem editedSource_image {s : ℝ} (hs : s∈Icc L R) :
    D.editedSource '' Icc a s = K.curve '' D.retainedParams s ∪ D.segments := by
  classical
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases h : ∃ i∈D.sites, t∈Ioo (D.cut i).1 (D.cut i).2
    · obtain ⟨i,hi,h⟩ := h
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,_,Ioo_subset_Icc_self (fraction_mem h),
        (D.editedSource_cut hi (Ioo_subset_Icc_self h)).symm⟩)
    · push_neg at h
      exact Or.inl ⟨t,⟨ht,h⟩,(D.editedSource_retained h).symm⟩
  · rintro (⟨t,ht,rfl⟩|chord)
    · exact ⟨t,ht.1,D.editedSource_retained ht.2⟩
    · obtain ⟨i,hi,u,hu,rfl⟩ := mem_iUnion₂.mp chord
      obtain ⟨al,li,ir,rL⟩ := D.order i hi
      let l := (D.cut i).1
      let r := (D.cut i).2
      have lr : l<r := li.trans ir
      let t := l + u*(r-l)
      have tI : t∈Icc l r :=
        ⟨le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr lr.le)),
        by dsimp [t]; linarith only [mul_le_of_le_one_left (sub_nonneg.mpr lr.le) hu.2]⟩
      have frac : (t-l)/(r-l)=u := by dsimp [t]; field_simp [(sub_pos.mpr lr).ne'] <;> ring
      exact ⟨t,⟨al.le.trans tI.1,tI.2.trans (rL.le.trans hs.1)⟩,
        (D.editedSource_cut hi tI).trans (congrArg (edge _ _) frac)⟩

theorem editedSource_endpoints {s : ℝ} (hs : s∈Icc L R) :
    D.editedSource a=K.curve a ∧ D.editedSource s=K.curve s := by
  constructor
  · exact D.editedSource_retained fun i hi h => lt_asymm (D.order i hi).1 h.1
  · exact D.editedSource_retained fun i hi h => (not_lt_of_ge ((D.order i hi).2.2.2.le.trans hs.1)) h.2

theorem edited_return_incidence (ha : a∈Ico 0 1) (Ra : R<a+1) {s : ℝ} (hs : s∈Icc L R)
    (as : a<s) (regular : s∉D.events) {t u : ℝ} (ht : t∈Icc a s) (hu : u∈Icc (0:ℝ) 1) :
    D.editedSource t = edge (K.curve s) (K.curve a) u ↔ (t=a ∧ u=1) ∨ (t=s ∧ u=0) := by
  have turn := hs.2.trans_lt Ra
  have ends := D.editedSource_endpoints hs
  have endpoints : K.curve s≠K.curve a := distinct_in_turn K ha le_rfl as turn
  have inj := D.editedSource_injOn ha Ra hs
  have rt (v : ℝ) : edge (K.curve s) (K.curve a) v = edge (K.curve a) (K.curve s) (1-v) := by
    unfold edge; module
  constructor
  · intro eq
    rcases hu.1.eq_or_lt with h|lo
    · subst u
      exact Or.inr ⟨inj ht (right_mem_Icc.mpr as.le) (by simpa [edge,ends.2] using! eq),rfl⟩
    rcases hu.2.eq_or_lt with h|up
    · subst u
      exact Or.inl ⟨inj ht (left_mem_Icc.mpr as.le) (by simpa [edge,ends.1] using! eq),rfl⟩
    exfalso
    have itu : 1-u∈Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    by_cases atA : t=a
    · subst t; rw [ends.1] at eq
      have both : edge (K.curve s) (K.curve a) 1 = edge (K.curve s) (K.curve a) u := by simpa [edge] using! eq
      exact up.ne' (edge_inj endpoints.symm both)
    by_cases atS : t=s
    · subst t; rw [ends.2] at eq
      have both : edge (K.curve s) (K.curve a) 0 = edge (K.curve s) (K.curve a) u := by simpa [edge] using! eq
      exact lo.ne (edge_inj endpoints.symm both)
    rw [rt] at eq
    by_cases h : ∃ i∈D.sites, t∈Ioo (D.cut i).1 (D.cut i).2
    · obtain ⟨i,hi,inside⟩ := h
      rw [D.editedSource_cut hi (Ioo_subset_Icc_self inside)] at eq
      exact regular (mem_iUnion₂.mpr ⟨i,hi,hs,_,fraction_mem inside,1-u,itu,eq⟩)
    · push_neg at h
      rw [D.editedSource_retained h] at eq
      obtain ⟨i,hi,inside⟩ := D.retained s hs t ⟨lt_of_le_of_ne ht.1 (Ne.symm atA),lt_of_le_of_ne ht.2 atS⟩ (1-u) itu eq
      exact h i hi inside
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [edge,ends.1,ends.2]

theorem family_eq_editedSource {s : ℝ} (hs : s∈Icc L R) :
    D.family s = D.editedSource '' Icc a s ∪ returnEdge K a s := by
  rw [D.editedSource_image hs]
  ext x
  change (_ ∨ _) ∨ _ ↔ (_ ∨ _) ∨ _
  tauto

end
end Trefoil.ResolvedSweep
