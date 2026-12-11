import TrexagonCompat
import TrexagonCompactSlab
import Trefoil.Statement

namespace Trefoil.DirectSlab
open Set
noncomputable section

variable {a b : ℝ}

def height (chart : (ℝ × ℂ) ≃ₜ Space) (x : Space) : ℝ := (chart.symm x).1

structure MonotoneWindow (chart : (ℝ × ℂ) ≃ₜ Space) (arc : ℝ → Space) (a b : ℝ) where
  lo : ℝ
  hi : ℝ
  interval : lo ≤ hi
  within : Icc lo hi ⊆ Icc 0 1
  increasing : StrictMonoOn (fun s => height chart (arc s)) (Icc lo hi)
  covers : height chart (arc lo) ≤ a ∧ b ≤ height chart (arc hi)
  localizes : ∀ s ∈ Icc (0:ℝ) 1, height chart (arc s) ∈ Icc a b → s ∈ Icc lo hi

theorem MonotoneWindow.unique_fiber {chart : (ℝ × ℂ) ≃ₜ Space} {arc : ℝ → Space}
    (w : MonotoneWindow chart arc a b) (cont : ContinuousOn arc (Icc 0 1)) :
    ∀ h : Icc a b, ∃! z : ℂ, chart ((h:ℝ),z) ∈ arc '' Icc 0 1 := by
  intro h
  let f := fun s => height chart (arc s)
  have c : ContinuousOn f (Icc w.lo w.hi) :=
    (continuous_fst.comp chart.symm.continuous).continuousOn.comp
      (cont.mono w.within) (mapsTo_univ _ _)
  obtain ⟨s,hs,meet⟩ := intermediate_value_Icc w.interval c
    (show (h:ℝ) ∈ Icc (f w.lo) (f w.hi) from
      ⟨w.covers.1.trans h.property.1,h.property.2.trans w.covers.2⟩)
  let z := (chart.symm (arc s)).2
  have atPoint : chart ((h:ℝ),z) = arc s := by
    have hx : (chart.symm (arc s)).1 = (h:ℝ) := meet
    rw [← hx]
    exact chart.apply_symm_apply _
  refine ⟨z,⟨s,w.within hs,atPoint.symm⟩,?_⟩
  rintro y ⟨t,ht,eq⟩
  have coords : chart.symm (arc t) = ((h:ℝ),y) := chart.symm_apply_eq.mpr eq
  have atHeight : f t = (h:ℝ) := congrArg Prod.fst coords
  have ht' := w.localizes t ht (show f t ∈ Icc a b by rw [atHeight]; exact h.property)
  have st : t=s := w.increasing.injOn ht' hs (atHeight.trans meet.symm)
  subst t
  exact (congrArg Prod.snd coords).symm

theorem monotone_arc_comparison (chart : (ℝ × ℂ) ≃ₜ Space)
    (ab : a ≤ b) (ret before after : ℝ → Space)
    (cr : ContinuousOn ret (Icc 0 1)) (cu : ContinuousOn before (Icc 0 1))
    (cv : ContinuousOn after (Icc 0 1))
    (wr : MonotoneWindow chart ret a b) (wu : MonotoneWindow chart before a b)
    (wv : MonotoneWindow chart after a b)
    (apart : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ret s = before t ∨ ret s = after t → height chart (ret s) ∉ Icc a b)
    (edit : ∀ t ∈ Icc (0:ℝ) 1, before t ≠ after t →
      height chart (before t) ∈ Ioo a b ∧ height chart (after t) ∈ Ioo a b) :
    AmbientIsotopic (ret '' Icc 0 1 ∪ before '' Icc 0 1)
      (ret '' Icc 0 1 ∪ after '' Icc 0 1) := by
  have dis : ∀ x ∈ ret '' Icc (0:ℝ) 1, (chart.symm x).1 ∈ Icc a b →
      x ∉ before '' Icc (0:ℝ) 1 ∪ after '' Icc (0:ℝ) 1 := by
    rintro _ ⟨s,hs,rfl⟩ inside (⟨t,ht,et⟩|⟨t,ht,et⟩)
    · exact apart s hs t ht (Or.inl et.symm) inside
    · exact apart s hs t ht (Or.inr et.symm) inside
  have outside (x : Space) (out : (chart.symm x).1 ∉ Ioo a b) :
      x ∈ before '' Icc (0:ℝ) 1 ↔ x ∈ after '' Icc (0:ℝ) 1 := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      by_cases eq : before t = after t
      · exact ⟨t,ht,eq.symm⟩
      · exact (out (edit t ht eq).1).elim
    · rintro ⟨t,ht,rfl⟩
      by_cases eq : before t = after t
      · exact ⟨t,ht,eq⟩
      · exact (out (edit t ht eq).2).elim
  exact compact_trace_comparison chart ab
    (isCompact_Icc.image_of_continuousOn cr) (isCompact_Icc.image_of_continuousOn cu)
    (isCompact_Icc.image_of_continuousOn cv) (wr.unique_fiber cr)
    (wu.unique_fiber cu) (wv.unique_fiber cv) dis outside

end
end Trefoil.DirectSlab
