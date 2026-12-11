import MatchedTerminalIntervals
import PeriodicSmoothClock
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set Filter Topology GPVPositionedWord GPVPositionedWord.Weight
open scoped ContDiff
noncomputable section

/-- The comparison clock can be chosen globally smooth with smooth inverse,
positive speed, and the identity on neighborhoods of both endpoints. -/
theorem smooth_tree_clock {X Y : Node} (D : Drawing X.1.val X.2) (F : Drawing Y.1.val Y.2)
    (intD : ∀ q, 0<D.shadow.visit q) (intF : ∀ q, 0<F.shadow.visit q) (same : bare X = bare Y) :
    ∃ (r : X.1.val.chordLabels ≃ Y.1.val.chordLabels) (C : TreeClock D F r),
      (∀ j, X.2 j.val=Y.2 (r j).val) ∧ ContDiff ℝ ∞ C.f ∧ ContDiff ℝ ∞ C.f.symm ∧
        (∀ x, 0<deriv C.f x) ∧ (∀ᶠ x in 𝓝 (0:ℝ), C.f x=x) ∧ (∀ᶠ x in 𝓝 (1:ℝ), C.f x=x) := by
  obtain ⟨r,sign,ord⟩ := bare_chord_visits D F same
  let x := fun q : X.1.val.chordLabels × Bool => chordVisit D q.1 q.2
  let y := fun q : X.1.val.chordLabels × Bool => chordVisit F (r q.1) q.2
  have hx : Function.Injective x := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    obtain ⟨eq,eq'⟩ := Prod.mk.inj (D.shadow.distinct eq)
    exact Prod.ext (Subtype.ext (congrArg (fun v : X.1.val.ActiveLabel => v.val) (D.labels.injective eq))) eq'
  have ix (i) : x i∈Ioo 0 1 := ⟨intD _,(D.shadow.inPeriod _).2⟩
  have iy (i) : y i∈Ioo 0 1 := ⟨intF _,(F.shadow.inPeriod _).2⟩
  obtain ⟨h,hm,germs⟩ := SmoothVisitClock.finite_smooth_visit_clock (anchor x) (anchor y) (anchor_inj x hx ix)
    (anchor_increasing x y ix iy (fun i j => (ord i.1 j.1 i.2 j.2).mp))
  have g0 : ∀ᶠ u in 𝓝 (0:ℝ), h.map u=u := by simpa only [anchor,sub_zero,zero_add] using germs (.inl false)
  have g1 : ∀ᶠ u in 𝓝 (1:ℝ), h.map u=u := by simpa only [anchor,add_sub_cancel] using germs (.inl true)
  let C : TreeClock D F r := ⟨h.map,hm,g0.self_of_nhds,g1.self_of_nhds,fun j b => germs (.inr (j,b))⟩
  exact ⟨r,C,sign,h.smooth,h.symm.smooth,h.speed,g0,g1⟩

/-- The same smooth clock is available as a degree-one lift on the full
periodic line, so both seam branches use one common smooth parametrization. -/
theorem periodic_smooth_tree_clock {X Y : Node} (D : Drawing X.1.val X.2) (F : Drawing Y.1.val Y.2)
    (intD : ∀ q, 0<D.shadow.visit q) (intF : ∀ q, 0<F.shadow.visit q) (same : bare X = bare Y) :
    ∃ (r : X.1.val.chordLabels ≃ Y.1.val.chordLabels) (C : TreeClock D F r),
      (∀ j, X.2 j.val=Y.2 (r j).val) ∧ ContDiff ℝ ∞ C.f ∧ ContDiff ℝ ∞ C.f.symm ∧
      (∀ x, 0<deriv C.f x) ∧ (∀ᶠ x in 𝓝 (0:ℝ), C.f x=x) ∧ (∀ᶠ x in 𝓝 (1:ℝ), C.f x=x) ∧
      ∀ x, C.f (x+1)=C.f x+1 := by
  obtain ⟨r,C,sign,cs,_,speed,id0,id1⟩ := smooth_tree_clock D F intD intF same
  let h : SmoothVisitClock := ⟨C.f,cs,speed⟩
  obtain ⟨e,per,agree⟩ := h.periodize id0 id1
  have z : ∀ᶠ x in 𝓝 (0:ℝ), e.map x=x := by
    filter_upwards [agree 0 (by simp),id0] with x a b using a.trans b
  have o : ∀ᶠ x in 𝓝 (1:ℝ), e.map x=x := by
    filter_upwards [agree 1 (by simp),id1] with x a b using a.trans b
  let T : TreeClock D F r := ⟨e.map,e.increasing,z.self_of_nhds,o.self_of_nhds,
    fun j b => by
      filter_upwards [agree (chordVisit D j b) (Ico_subset_Icc_self (D.shadow.inPeriod _)),C.germs j b] with x a b using a.trans b⟩
  exact ⟨r,T,sign,e.smooth,e.symm.smooth,e.speed,z,o,per⟩

end
end KnotRemanence.Oriented.PullValue.Drawing
