import IntrexagonUniformCone436
import TransferProgress

/-!
# Cone collisions on the two original source arcs

The public hypotheses in this file contain only four source parameters, their
good plane, and a proper crossing of the two diagonals. In particular, no
closed-loop separation, private-cut construction, or nonsplitness is assumed.

The existing local recognition and uniform-clearance results are reused after
their auxiliary geometric hypotheses have been derived from these data.
-/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private independent_three from GoodPlaneExtraction
noncomputable section

/-- The data at a proper crossing of four original points in a good plane. -/
structure OriginalArcCut (K : AnalyticKnot) (a l r b : ℝ) (G : GoodCut K) : Prop where
  order : a < l ∧ l < r ∧ r < b ∧ b < a + 1
  hits : G.normal (K.curve a) = G.level ∧ G.normal (K.curve l) = G.level ∧
    G.normal (K.curve r) = G.level ∧ G.normal (K.curve b) = G.level
  crosses : ∃ v ∈ Ioo (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) 1,
    edge (K.curve l) (K.curve r) v = edge (K.curve a) (K.curve b) w

/-- The plane's transversality supplies the full crossing frame automatically. -/
theorem OriginalArcCut.transverse {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) :
    LinearIndependent ℝ ![deriv K.curve b, K.curve r - K.curve l,
      K.curve b - K.curve a] := by
  obtain ⟨al, lr, rb, short⟩ := cut.order
  obtain ⟨ga, gl, gr, gb⟩ := cut.hits
  obtain ⟨v, hv, w, hw, cross⟩ := cut.crosses
  have base := G.noThree l r a gl gr ga
    (curve_distinct_short K lr (by linarith))
    (curve_distinct_short K al (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith)).symm
  have rel : K.curve a - K.curve l =
      v • (K.curve r - K.curve l) - w • (K.curve b - K.curve a) := by
    calc
      _ = v • (K.curve r - K.curve l) - w • (K.curve b - K.curve a) +
          (edge (K.curve a) (K.curve b) w - edge (K.curve l) (K.curve r) v) := by
            unfold edge; module
      _ = _ := by rw [cross, sub_self, add_zero]
  have dirs : LinearIndependent ℝ ![K.curve r - K.curve l, K.curve b - K.curve a] := by
    apply Fintype.linearIndependent_iff.mpr
    intro k eq i
    simp only [Fin.sum_univ_two] at eq
    change k 0 • (K.curve r - K.curve l) + k 1 • (K.curve b - K.curve a) = 0 at eq
    have dep : (w * k 0 + v * k 1) • (K.curve r - K.curve l) +
        (-k 1) • (K.curve a - K.curve l) = 0 := by
      rw [rel]
      calc
        _ = w • (k 0 • (K.curve r - K.curve l) +
            k 1 • (K.curve b - K.curve a)) := by module
        _ = 0 := by rw [eq, smul_zero]
    have coeff := Fintype.linearIndependent_iff.mp base ![w * k 0 + v * k 1, -k 1]
      (by simpa [Fin.sum_univ_two] using dep)
    have k1 : k 1 = 0 := by simpa using coeff 1
    have k0 : k 0 = 0 := by
      have h : w * k 0 = 0 := by simpa [k1] using coeff 0
      exact (mul_eq_zero.mp h).resolve_left hw.1.ne'
    fin_cases i
    · exact k0
    · exact k1
  exact independent_three (G.transverse b gb)
    (by rw [map_sub, gr, gl, sub_self]) (by rw [map_sub, gb, ga, sub_self]) dirs

/-- Auxiliary closing sides introduce no extra assumption at a good-plane crossing. -/
theorem OriginalArcCut.privateCut {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) : PrivateCut K a l r b G := by
  obtain ⟨al, lr, rb, short⟩ := cut.order
  obtain ⟨ga, gl, gr, gb⟩ := cut.hits
  obtain ⟨v, hv, w, hw, cross⟩ := cut.crosses
  exact ⟨cut.order, cut.hits, cut.crosses, cut.transverse,
    simple_of_good_hits G al (by linarith) ga gl,
    simple_of_good_hits G rb (by linarith) gr gb,
    private_loops_disjoint G al lr rb short ga gl gr gb hv hw cross cut.transverse⟩

/-- The original arc is precisely the curve image of a closed source interval. -/
def originalArc (K : AnalyticKnot) (u v : ℝ) : Set Space := K.curve '' Icc u v

theorem originalArc_subset_closedArc (K : AnalyticKnot) (u v : ℝ) :
    originalArc K u v ⊆ closedArc K u v := fun _ h => Or.inl h

private theorem sweep_mono (A : Space) {S T : Set Space} (h : S ⊆ T) :
    AlignedCut.sweep A S ⊆ AlignedCut.sweep A T := by
  rintro x ⟨s, hs, E, hE, eq⟩
  exact ⟨s, hs, E, h hE, eq⟩

/-- With no inscribed trefoil, every sufficiently small positive midpoint
contraction of the late original arc misses the cone on the early original arc. -/
theorem original_arcs_clear_at_all_small_scales
    {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l))
        (shifted ((1/2 : ℝ) • (K.curve b + K.curve r)) ε '' originalArc K r b) := by
  obtain ⟨δ, hd, clear⟩ := private_radial_clear_at_all_small_scales cut.privateCut noHexagon
  refine ⟨δ, hd, fun ε he => (clear ε he).mono ?_ ?_⟩
  · exact sweep_mono _ (originalArc_subset_closedArc K a l)
  · exact image_mono (originalArc_subset_closedArc K r b)

/-- A collision at any sufficiently small positive scale supplies six original
curve vertices in source order, forming an embedded polygon ambient-isotopic
to a trefoil. The output is the project's full `HasTrefoilHexagon` predicate. -/
theorem original_arc_cone_collision_supplies_hexagon
    {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : OriginalArcCut K a l r b G) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      ¬Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l))
        (shifted ((1/2 : ℝ) • (K.curve b + K.curve r)) ε '' originalArc K r b) →
      HasTrefoilHexagon K := by
  classical
  by_cases yes : HasTrefoilHexagon K
  · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, fun _ _ _ => yes⟩
  obtain ⟨δ, hd, clear⟩ := original_arcs_clear_at_all_small_scales cut yes
  exact ⟨δ, hd, fun ε he hit => False.elim (hit (clear ε he))⟩

end
end Trefoil.OneHole.Extraction
