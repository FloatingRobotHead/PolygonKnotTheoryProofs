import Intrexagon.FixedReturn.OrderedMotion
import Intrexagon.FixedReturn.CornerClearance

/-!
# Active-chord attachments from the actual private stage

The retained early originals meet CD only at C, and the untouched late
original arc meets it only at D.  These are consequences of the private
ball, strict height order, and protection of the actual fixed stage trace.
They require no noncollinearity assertion for an unanchored triple C,D,s.
-/

namespace Trefoil.FixedReturn
open Set Metric OneHole OneHole.Extraction
noncomputable section

theorem chordTrace_eq_seg (g : ℝ → Space) (c d : ℝ) :
    chordTrace g c d = seg (g c) (g d) := by
  ext Y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.property, rfl⟩

private theorem original_in_ball_misses_return
    {K : AnalyticKnot} {a f t ρ : ℝ} (short : f < a+1)
    (regular : ¬contact K a f) (ht : t ∈ Icc a f) (o : Space)
    (inside : K.curve t ∈ ball o ρ)
    (farA : ρ ≤ dist (K.curve a) o) (farF : ρ ≤ dist (K.curve f) o) :
    K.curve t ∉ chordTrace K.curve a f := by
  have ta : t ≠ a := by
    intro eq
    rw [eq] at inside
    exact not_lt_of_ge farA inside
  have tf : t ≠ f := by
    intro eq
    rw [eq] at inside
    exact not_lt_of_ge farF inside
  have clear := original_interval_misses_regular_return K
    (lt_of_le_of_ne ht.1 ta.symm) (lt_of_le_of_ne ht.2 tf) short regular
  intro hit
  exact disjoint_left.mp clear ⟨t, ⟨le_rfl, le_rfl⟩, rfl⟩ hit

namespace PrivateStageGeometry
variable {K : AnalyticKnot} {a f : ℝ} {n : ℕ} {W : OrderedWindows a f n} {i : Fin n}

private theorem active_chord_in_ball (G : PrivateStageGeometry K W i)
    {d : ℝ} (hd : d ∈ Icc (W.left i) (W.right i)) {Y : Space}
    (onChord : Y ∈ chordTrace K.curve (W.left i) d) : Y ∈ ball G.center G.radius := by
  obtain ⟨u, hu, rfl⟩ := onChord
  exact convex_ball G.center G.radius
    (G.original_inside _ (left_mem_Icc.mpr (W.order i).2.1.le)) (G.original_inside d hd)
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

/-- For original points in the fixed trace, the active chord's only possible
attachment is C.  The AF alternative in the protection condition is excluded
using original return regularity and the private ball. -/
theorem fixed_original_active_attachment (G : PrivateStageGeometry K W i)
    {d t : ℝ} (hd : d ∈ Ioo (W.left i) (W.right i))
    (ht : t ∈ Icc a f) (short : f < a+1) (regular : ¬contact K a f)
    (fixed : K.curve t ∈ W.fixedTrace K.curve i)
    (onChord : K.curve t ∈ chordTrace K.curve (W.left i) d) :
    K.curve t = K.curve (W.left i) := by
  have ball := G.active_chord_in_ball (Ioo_subset_Icc_self hd) onChord
  have cmem := Ioo_subset_Icc_self G.cut_interior
  have dmem := (Icc_subset_Icc cmem.1 G.window_end.2) (Ioo_subset_Icc_self hd)
  have cd : G.height (K.curve (W.left i)) < G.height (K.curve d) :=
    G.height_increasing cmem dmem hd.1
  have de : G.height (K.curve d) < G.height (K.curve (W.right i)) :=
    G.height_increasing dmem G.window_end hd.2
  obtain ⟨u, hu, equation⟩ := onChord
  have heights := congrArg G.height equation
  simp only [edge, map_add, map_smul, smul_eq_mul] at heights
  rcases G.retained_safe _ fixed with onReturn | far | low | high
  · exact False.elim (original_in_ball_misses_return short regular ht G.center ball
      G.return_left_outside G.return_right_outside onReturn)
  · exact False.elim (not_lt_of_ge far ball)
  · have zero : u = 0 := by nlinarith [hu.1]
    simpa only [zero, edge, sub_zero, one_smul, zero_smul, add_zero] using equation.symm
  · exfalso
    nlinarith [hu.1, hu.2]

/-- The actual retained early originals have precisely the allowed C
attachment to the complete active chord CD. -/
theorem retained_early_active_attachment (G : PrivateStageGeometry K W i)
    {d : ℝ} (hd : d ∈ Ioo (W.left i) (W.right i))
    (short : f < a+1) (regular : ¬contact K a f) :
    W.earlyRetained K.curve i ∩ seg (K.curve (W.left i)) (K.curve d) ⊆
      {K.curve (W.left i)} := by
  rintro Y ⟨⟨t, ht, rfl⟩, onChord⟩
  have kept : t ∈ W.retainedParams (i.val+1) := by
    rw [W.retainedParams_succ]
    exact ⟨ht.1, fun cut => not_lt_of_ge ht.2.2 cut.1⟩
  have fixed : K.curve t ∈ W.fixedTrace K.curve i := Or.inl (Or.inl ⟨t, kept, rfl⟩)
  rw [←chordTrace_eq_seg] at onChord
  exact G.fixed_original_active_attachment hd ht.1.1 short regular fixed onChord

/-- The entire untouched original late arc, not only the suffix within the
active private window, has precisely the allowed D attachment to CD. -/
theorem original_late_active_attachment (G : PrivateStageGeometry K W i)
    {d : ℝ} (hd : d ∈ Ioo (W.left i) (W.right i))
    (short : f < a+1) (regular : ¬contact K a f) :
    originalArc K d f ∩ seg (K.curve (W.left i)) (K.curve d) ⊆ {K.curve d} := by
  rintro Y ⟨⟨t, ht, rfl⟩, onChord⟩
  rw [←chordTrace_eq_seg] at onChord
  have cmem := Ioo_subset_Icc_self G.cut_interior
  have dmem := (Icc_subset_Icc cmem.1 G.window_end.2) (Ioo_subset_Icc_self hd)
  have cd : G.height (K.curve (W.left i)) < G.height (K.curve d) :=
    G.height_increasing cmem dmem hd.1
  by_cases within : t ≤ W.right i
  · have tmem := (Icc_subset_Icc cmem.1 G.window_end.2) ⟨hd.1.le.trans ht.1, within⟩
    obtain ⟨u, hu, equation⟩ := onChord
    have heights := congrArg G.height equation
    simp only [edge, map_add, map_smul, smul_eq_mul] at heights
    have same : t = d := by
      by_contra different
      have strict : d < t := lt_of_le_of_ne ht.1 (Ne.symm different)
      have high : G.height (K.curve d) < G.height (K.curve t) :=
        G.height_increasing dmem tmem strict
      nlinarith [hu.1, hu.2]
    simp only [same, mem_singleton_iff]
  · have after : W.right i ≤ t := (lt_of_not_ge within).le
    have kept : t ∈ W.retainedParams (i.val+1) := by
      rw [←W.activeParams_right i,
        W.activeParams_early_late i (right_mem_Icc.mpr (W.order i).2.1.le)]
      exact Or.inr ⟨after, ht.2⟩
    have fixed : K.curve t ∈ W.fixedTrace K.curve i := Or.inl (Or.inl ⟨t, kept, rfl⟩)
    have source : t ∈ Icc a f := ⟨(W.order i).1.le.trans (hd.1.le.trans ht.1), ht.2⟩
    have same := G.fixed_original_active_attachment hd source short regular fixed onChord
    have distinct := curve_distinct_short K (hd.1.trans_le ht.1)
      (show t < W.left i+1 by linarith [ht.2, (W.order i).1])
    exact False.elim (distinct same)

/-- The two corner-clearance premises are now discharged for the actual
ordered stage. Only the anchored cutting plane is used in recognition. -/
theorem early_late_corner_clearance (G : PrivateStageGeometry K W i)
    {d v w : ℝ} {plane : AnchoredGoodCut K a f} {P : Space}
    (hd : d ∈ Ioo (W.left i) (W.right i))
    (cut : OriginalArcCut K a (W.left i) d f plane) (noHex : ¬HasTrefoilHexagon K)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (pl : P = edge (K.curve (W.left i)) (K.curve d) v)
    (pa : P = edge (K.curve a) (K.curve f) w) :
    Disjoint (AlignedCut.sweep (K.curve a) (W.earlyRetained K.curve i))
        (triangleDisk P (K.curve f) (K.curve d)) ∧
      Disjoint (AlignedCut.sweep (K.curve f) (originalArc K d f))
        (triangleDisk P (K.curve a) (K.curve (W.left i))) := by
  have short := cut.order.2.2.2
  have regular := plane.no_original_return_contact
    ((W.order i).1.trans ((W.order i).2.1.trans (W.order i).2.2)) short
  exact ⟨retained_cone_misses_late_triangle cut noHex
    (W.earlyRetained_subset_original K.curve i)
    (G.retained_early_active_attachment hd short regular) hv hw pl pa,
    late_cone_misses_early_triangle cut noHex
      (G.original_late_active_attachment hd short regular) hv hw pl pa⟩

end PrivateStageGeometry
end
end Trefoil.FixedReturn
