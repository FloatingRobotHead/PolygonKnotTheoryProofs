import ThreePiercingTransverse
import NondevelopableTemplate
import CyclicSourceOrder

/-!
# Three transverse piercings recognize an original trefoil hexagon

The geometric predicate records an intersection with strictly positive segment
and triangle coefficients and transversality to the triangle plane. The main
recognition theorem is the manuscript's Lemma 2. Its target is the existing
embedded polygon and explicit torus-trefoil ambient-isotopy predicate.

The final theorem handles original parameters in any interval of length less
than one. The existing cyclic-source-order theorem supplies the normalized
parameters in the public conclusion.
-/

namespace Trefoil.FixedReturn
open Set ThreePiercingChamber
noncomputable section

/-- The open segment `PQ` meets the interior of the nondegenerate triangle
`ABC`, transversely to its plane. Positive coefficients express the two
relative-interior conditions. -/
def Pierces (P Q A B C : Space) : Prop :=
  Nonempty (PositiveIncidence P Q A B C) ∧
    LinearIndependent ℝ ![A-C, B-C, Q-P]

/-- Recover ordinary affine parameters from the piercing predicate. -/
theorem Pierces.exists_parameters {P Q A B C : Space}
    (h : Pierces P Q A B C) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ α β γ : ℝ,
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      edge P Q u = α • A + β • B + γ • C := by
  obtain ⟨⟨h⟩, _⟩ := h
  refine ⟨h.q, ⟨h.q_pos, ?_⟩, h.a, h.b, h.c,
    h.a_pos, h.b_pos, h.c_pos, h.triangle_sum, ?_⟩
  · linarith [h.p_pos, h.segment_sum]
  · have hp : 1-h.q = h.p := by linarith [h.segment_sum]
    simpa only [edge, hp] using h.incidence

/-- A proper affine intersection and a transverse triangle frame give a
piercing. No knot-theoretic conclusion is included in these hypotheses. -/
theorem pierces_of_parameters {P Q A B C : Space}
    {u α β γ : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = 1)
    (hit : edge P Q u = α • A + β • B + γ • C)
    (transverse : LinearIndependent ℝ ![A-C, B-C, Q-P]) :
    Pierces P Q A B C := by
  refine ⟨⟨⟨1-u, u, α, β, γ, sub_pos.mpr hu.2, hu.1,
    hα, hβ, hγ, by ring, hsum, ?_⟩⟩, transverse⟩
  exact hit

/-- The three cyclic transverse piercings imply that the six-edge polygon is
embedded and ambient-isotopic to the explicit torus trefoil or its mirror. -/
theorem three_piercings_trefoil {A B C D E F : Space}
    (ab : Pierces A B C D E)
    (cd : Pierces C D E F A)
    (ef : Pierces E F A B C) :
    Function.Injective (polygonMap (![A,B,C,D,E,F] : Fin 6 → Space)) ∧
      ∃ mirror : Bool,
        AmbientIsotopic
          (range (polygonMap (![A,B,C,D,E,F] : Fin 6 → Space)))
          (torusTrefoil mirror) := by
  obtain ⟨⟨hAB⟩, _⟩ := ab
  obtain ⟨⟨hCD⟩, transverse⟩ := cd
  obtain ⟨⟨hEF⟩, _⟩ := ef
  obtain ⟨chamber⟩ :=
    chamber_of_transverse_incidences hEF hAB hCD transverse
  exact Nondevelopable.chamber_trefoil chamber
    (frame_independent_of_transverse_incidence hCD transverse)

/-- Three piercings on six ordered original source points in one turn yield
the full public Intrexagon conclusion. -/
theorem hasTrefoilHexagon_of_three_piercings
    (K : AnalyticKnot) (t : Fin 6 → ℝ)
    (ordered : StrictMono t) (span : t 5 < t 0 + 1)
    (ab : Pierces (K.curve (t 0)) (K.curve (t 1))
      (K.curve (t 2)) (K.curve (t 3)) (K.curve (t 4)))
    (cd : Pierces (K.curve (t 2)) (K.curve (t 3))
      (K.curve (t 4)) (K.curve (t 5)) (K.curve (t 0)))
    (ef : Pierces (K.curve (t 4)) (K.curve (t 5))
      (K.curve (t 0)) (K.curve (t 1)) (K.curve (t 2))) :
    HasTrefoilHexagon K := by
  obtain ⟨embedded, mirror, isotopy⟩ := three_piercings_trefoil ab cd ef
  have vertices :
      (![K.curve (t 0), K.curve (t 1), K.curve (t 2),
          K.curve (t 3), K.curve (t 4), K.curve (t 5)] : Fin 6 → Space) =
        K.curve ∘ t := by
    funext i
    fin_cases i <;> rfl
  rw [vertices] at embedded isotopy
  exact hexagon_of_cyclic_source_order K t ordered span embedded mirror isotopy

end
end Trefoil.FixedReturn

