import Intrexagon.FixedReturn.Restoration

/-!
# Supported windows with a fixed return

Only the initial active endpoint C must lie in its fixed good plane AFC.
The advancing endpoint D may be anywhere later in the supported window.
This removes a second plane-hit hypothesis from the supported-cut argument.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
open private independent_three from GoodPlaneExtraction
noncomputable section

/-- A supporting plane through AF is strictly positive at an interior
original hit C of the anchored good plane AFC. -/
theorem AnchoredGoodCut.strict_at_supported_hit {K : AnalyticKnot} {a f c l r : ℝ}
    (G : AnchoredGoodCut K a f) (inside : c ∈ Ioo l r)
    (hit : G.normal (K.curve c) = G.level)
    (ca : K.curve c ≠ K.curve a) (fa : K.curve f ≠ K.curve a)
    (fc : K.curve f ≠ K.curve c)
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve f) = H (K.curve a))
    (side : ∀ s ∈ Ioo l r, H (K.curve a) ≤ H (K.curve s)) :
    H (K.curve a) < H (K.curve c) := by
  by_contra neg
  have atC : H (K.curve c) = H (K.curve a) :=
    le_antisymm (le_of_not_gt neg) (side c inside)
  have localMin : IsLocalMin (fun s => H (K.curve s)) c := by
    filter_upwards [isOpen_Ioo.mem_nhds inside] with s hs
    simpa only [atC] using side s hs
  have velocity : H (deriv K.curve c) = 0 := localMin.hasDerivAt_eq_zero
    (H.hasFDerivAt.comp_hasDerivAt c (K.analytic c trivial).differentiableAt.hasDerivAt)
  let v : Fin 3 → Space := ![deriv K.curve c, K.curve c-K.curve a, K.curve f-K.curve a]
  have ind : LinearIndependent ℝ v := independent_three (G.transverse c hit)
    (by rw [map_sub, hit, G.left_hit, sub_self])
    (by rw [map_sub, G.right_hit, G.left_hit, sub_self])
    (G.noThree a c f (Or.inl rfl) G.left_hit hit G.right_hit ca fa fc)
  have zero (i : Fin 3) : H (v i) = 0 := by
    fin_cases i
    · exact velocity
    · simp [v, atC]
    · simp [v, returnPlane]
  have kernel : Submodule.span ℝ (range v) ≤ LinearMap.ker H.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact zero i)
  have full : Submodule.span ℝ (range v) = ⊤ :=
    ind.span_eq_top_of_card_eq_finrank (by simp)
  rw [full] at kernel
  exact nonzero (ContinuousLinearMap.ext (fun x =>
    kernel (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ Space))))

private theorem supported_active_data {K : AnalyticKnot} {a c d f l r : ℝ}
    (G : AnchoredGoodCut K a f)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (insideC : c ∈ Ioo l r) (insideD : d ∈ Ioo l r)
    (hit : G.normal (K.curve c) = G.level)
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve f) = H (K.curve a))
    (side : ∀ s ∈ Ioo l r, H (K.curve a) ≤ H (K.curve s)) :
    (∀ s ∈ Icc c d, H (K.curve a) ≤ H (K.curve s)) ∧
    H (K.curve a) < H (K.curve c) ∧
    (∀ x ∈ edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1,
      H x = H (K.curve a)) := by
  obtain ⟨ac, cd, df, short⟩ := order
  refine ⟨fun s hs => side s ⟨insideC.1.trans_le hs.1, hs.2.trans_lt insideD.2⟩,
    G.strict_at_supported_hit insideC hit
      (curve_distinct_short K ac (by linarith))
      (curve_distinct_short K (ac.trans (cd.trans df)) short)
      (curve_distinct_short K (cd.trans df) (by linarith)) H nonzero returnPlane side, ?_⟩
  rintro x ⟨u, _, rfl⟩
  simp only [edge, map_add, map_smul, smul_eq_mul, returnPlane]
  ring

/-- Every active supported cut has a clear interpolation track; its terminal
endpoint need not belong to the fixed cutting plane. -/
theorem supported_active_graph_track_clear {K : AnalyticKnot} {a c d f l r : ℝ}
    (G : AnchoredGoodCut K a f)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (insideC : c ∈ Ioo l r) (insideD : d ∈ Ioo l r)
    (hit : G.normal (K.curve c) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc c d))
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve f) = H (K.curve a))
    (side : ∀ s ∈ Ioo l r, H (K.curve a) ≤ H (K.curve s))
    (regular : ¬contact K a f) :
    Disjoint (Cap.graphChordTrack K.curve p c d)
      (edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) := by
  obtain ⟨side', strict, inPlane⟩ :=
    supported_active_data G order insideC insideD hit H nonzero returnPlane side
  exact Intrexagon.RelativeGraph.graphChordTrack_disjoint_of_halfspace K.curve order.2.1 p mono H
    side' (Or.inl strict) inPlane
    (original_interval_misses_regular_return K order.1 order.2.2.1 order.2.2.2 regular)

/-- The actual ambient motion for an arbitrary positive active cut in a
supported window fixes a positive neighborhood of the fixed return. -/
theorem restore_supported_active_cut {K : AnalyticKnot} {a c d f l r : ℝ}
    (G : AnchoredGoodCut K a f)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (insideC : c ∈ Ioo l r) (insideD : d ∈ Ioo l r)
    (hit : G.normal (K.curve c) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc c d))
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve f) = H (K.curve a))
    (side : ∀ s ∈ Ioo l r, H (K.curve a) ≤ H (K.curve s))
    (regular : ¬contact K a f)
    (o : Space) (ρ : ℝ) (positive : 0 < ρ)
    (near : ∀ s ∈ Icc c d, K.curve s ∈ closedBall o (ρ/4)) :
    ∃ δ > 0, ∃ J : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => J z.1 z.2) ∧
      Continuous (fun z : Time × Space => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧
      (∀ t x, (2*ρ ≤ dist x o ∨ p x ≤ p (K.curve c) ∨ p (K.curve d) ≤ p x) ∨
        x ∈ cthickening δ (edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) →
        J t x = x) ∧
      J 1 '' (K.curve '' Icc c d) = edge (K.curve c) (K.curve d) '' Icc 0 1 := by
  obtain ⟨side', strict, inPlane⟩ :=
    supported_active_data G order insideC insideD hit H nonzero returnPlane side
  have closed : IsClosed (edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  exact Intrexagon.RelativeGraph.restore_halfspace_cut K.curve K.analytic.continuous
    order.2.1 p mono H side' (Or.inl strict) closed inPlane
    (original_interval_misses_regular_return K order.1 order.2.2.1 order.2.2.2 regular)
    o ρ positive near

/-- A supported active cut preserves the returned trace relative to every
retained component in the explicitly fixed region of the motion. -/
theorem restore_supported_active_cut_relative {K : AnalyticKnot} {a c d f l r : ℝ}
    (G : AnchoredGoodCut K a f)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (insideC : c ∈ Ioo l r) (insideD : d ∈ Ioo l r)
    (hit : G.normal (K.curve c) = G.level)
    (p : Space →L[ℝ] ℝ) (mono : StrictMonoOn (p ∘ K.curve) (Icc c d))
    (H : Space →L[ℝ] ℝ) (nonzero : H ≠ 0)
    (returnPlane : H (K.curve f) = H (K.curve a))
    (side : ∀ s ∈ Ioo l r, H (K.curve a) ≤ H (K.curve s))
    (regular : ¬contact K a f)
    (o : Space) (ρ : ℝ) (positive : 0 < ρ)
    (near : ∀ s ∈ Icc c d, K.curve s ∈ closedBall o (ρ/4)) :
    ∃ δ > 0, ∀ S : Set Space,
      (∀ x ∈ S, (2*ρ ≤ dist x o ∨ p x ≤ p (K.curve c) ∨ p (K.curve d) ≤ p x) ∨
        x ∈ cthickening δ (edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1)) →
      AmbientIsotopicFixing (S ∪ edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1)
        ((S ∪ edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) ∪
          edge (K.curve c) (K.curve d) '' Icc 0 1)
        ((S ∪ edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) ∪
          K.curve '' Icc c d) := by
  obtain ⟨side', strict, inPlane⟩ :=
    supported_active_data G order insideC insideD hit H nonzero returnPlane side
  have closed : IsClosed (edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed
  obtain ⟨δ, posδ, restore⟩ := Intrexagon.RelativeGraph.restore_halfspace_cut_relative
    K.curve K.analytic.continuous order.2.1 p mono H side' (Or.inl strict) closed inPlane
    (original_interval_misses_regular_return K order.1 order.2.2.1 order.2.2.2 regular)
    o ρ positive near
  refine ⟨δ, posδ, ?_⟩
  intro S safe
  have safe' (x : Space)
      (hx : x ∈ S ∪ edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) :
      (2*ρ ≤ dist x o ∨ p x ≤ p (K.curve c) ∨ p (K.curve d) ≤ p x) ∨
        x ∈ cthickening δ (edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1) := by
    rcases hx with hx | hx
    · exact safe x hx
    · exact Or.inr (self_subset_cthickening _ hx)
  simpa only [union_assoc, union_self] using restore _ safe'

end
end Trefoil.FixedReturn
