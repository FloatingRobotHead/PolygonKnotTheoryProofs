module

public import KnotRemanence.DimensionProjection
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Hausdorff dimension of regular level sets, proved from strict derivatives.
This supplies a dimension theorem rather than assuming a chart cover.
Application to all singular analytic incidence strata remains separate. -/

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section

theorem zero_slice_dimH {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] :
    dimH {p : F × G | p.1 = 0} = Module.finrank ℝ G := by
  have hi : Isometry (fun y : G => ((0 : F), y)) := by
    intro x y
    simp [Prod.edist_eq]
  have he : (fun y : G => ((0 : F), y)) '' univ = {p : F × G | p.1 = 0} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [← he, hi.dimH_image, Real.dimH_univ_eq_finrank]

theorem antilipschitz_level_dimH_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (S : Set E) (h : E → F × G) (C : ℝ≥0)
    (ha : AntilipschitzWith C (S.domRestrict h)) (hz : ∀ x ∈ S, (h x).1 = 0) :
    dimH S ≤ Module.finrank ℝ G := by
  have he : dimH (univ : Set S) = dimH S := by
    simpa using (isometry_subtype_coe.dimH_image (univ : Set S)).symm
  have hs : (S.domRestrict h) '' univ ⊆ {p : F × G | p.1 = 0} := by
    rintro _ ⟨x, _, rfl⟩
    exact hz x.val x.property
  calc
    dimH S = dimH (univ : Set S) := he.symm
    _ ≤ dimH ((S.domRestrict h) '' univ) := ha.le_dimH_image univ
    _ ≤ dimH {p : F × G | p.1 = 0} := dimH_mono hs
    _ = Module.finrank ℝ G := zero_slice_dimH

/-- If the equations together with complementary coordinates have an invertible
strict derivative at every point of a level subset, that subset has dimension
at most the number of complementary coordinates. No chart cover is an input. -/
theorem regular_level_dimH_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (S : Set E) (h : E → F × G) (hz : ∀ x ∈ S, (h x).1 = 0)
    (hd : ∀ x ∈ S, ∃ e : E ≃L[ℝ] (F × G), HasStrictFDerivAt h (e : E →L[ℝ] (F × G)) x) :
    dimH S ≤ Module.finrank ℝ G := by
  by_contra! hdim
  obtain ⟨x, hx, hlarge⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hdim
  obtain ⟨e, he⟩ := hd x hx
  obtain ⟨U, hxU, hU, happrox⟩ := he.approximates_deriv_on_open_nhds
  have hsmall : Subsingleton E ∨
      ‖(e.symm : (F × G) →L[ℝ] E)‖₊⁻¹ / 2 < ‖(e.symm : (F × G) →L[ℝ] E)‖₊⁻¹ :=
    e.subsingleton_or_nnNorm_symm_pos.imp id (fun hp => half_lt_self (inv_pos.mpr hp))
  have ha := (happrox.mono_set (inter_subset_right : S ∩ U ⊆ U)).antilipschitzWith hsmall
  have hb := antilipschitz_level_dimH_le (S ∩ U) h _ ha (fun y hy => hz y hy.1)
  have hnhds : S ∩ U ∈ 𝓝[S] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU))
  exact (not_lt_of_ge hb) (hlarge (S ∩ U) hnhds)

/-- Countably many regular derivative-level strata retain the same dimension
bound. The derivatives and level equations, not a dimension assertion for each
stratum, are the inputs. -/
theorem countable_regular_levels_dimH_le {C E F G : Type*} [Countable C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (S : C → Set E) (h : C → E → F × G) (hz : ∀ c x, x ∈ S c → (h c x).1 = 0)
    (hd : ∀ c x, x ∈ S c → ∃ e : E ≃L[ℝ] (F × G),
      HasStrictFDerivAt (h c) (e : E →L[ℝ] (F × G)) x) :
    dimH (⋃ c, S c) ≤ Module.finrank ℝ G := by
  rw [dimH_iUnion]
  exact iSup_le (fun c => regular_level_dimH_le (S c) (h c) (hz c) (hd c))

end
end KnotRemanence
