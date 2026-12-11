module

public import KnotRemanence.OrderedSourcePaths
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- A continuous curve with matching endpoints is a closed curve on the actual
parameter circle. Injectivity is required only on a half-open fundamental interval. -/
def closedSource {E : Type*} (L a : ℝ) [Fact (0 < L)] (γ : ℝ → E) : AddCircle L → E :=
  AddCircle.liftIco L a γ

theorem closedSource_continuous {E : Type*} [TopologicalSpace E]
    (L a : ℝ) [Fact (0 < L)] (γ : ℝ → E)
    (hc : ContinuousOn γ (Icc a (a+L))) (he : γ a = γ (a+L)) :
    Continuous (closedSource L a γ) := AddCircle.liftIco_continuous he hc

theorem closedSource_injective {E : Type*} (L a : ℝ) [Fact (0 < L)] (γ : ℝ → E)
    (hi : InjOn γ (Ico a (a+L))) : Function.Injective (closedSource L a γ) := by
  intro x y h
  apply (AddCircle.equivIco L a).injective
  apply Subtype.ext
  exact hi (AddCircle.equivIco L a x).property (AddCircle.equivIco L a y).property h

theorem closedSource_range {E : Type*} (L a : ℝ) [Fact (0 < L)] (γ : ℝ → E) :
    range (closedSource L a γ) = γ '' Ico a (a+L) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(AddCircle.equivIco L a x).property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(t : AddCircle L),AddCircle.liftIco_coe_apply ht⟩

theorem closedSource_isClosedEmbedding {E : Type*} [TopologicalSpace E] [T2Space E]
    (L a : ℝ) [Fact (0 < L)] (γ : ℝ → E)
    (hc : ContinuousOn γ (Icc a (a+L))) (he : γ a = γ (a+L))
    (hi : InjOn γ (Ico a (a+L))) : IsClosedEmbedding (closedSource L a γ) :=
  (closedSource_continuous L a γ hc he).isClosedEmbedding (closedSource_injective L a γ hi)

/-- The same closed source, now with Mathlib's unit complex circle as domain. -/
def unitCircleSource {E : Type*} (L a : ℝ) [hL : Fact (0 < L)] (γ : ℝ → E) : Circle → E :=
  closedSource L a γ ∘ (AddCircle.homeomorphCircle hL.out.ne').symm

theorem unitCircleSource_isClosedEmbedding {E : Type*} [TopologicalSpace E] [T2Space E]
    (L a : ℝ) [Fact (0 < L)] (γ : ℝ → E)
    (hc : ContinuousOn γ (Icc a (a+L))) (he : γ a = γ (a+L))
    (hi : InjOn γ (Ico a (a+L))) : IsClosedEmbedding (unitCircleSource L a γ) :=
  (closedSource_isClosedEmbedding L a γ hc he hi).comp
    (AddCircle.homeomorphCircle (Fact.out : 0 < L).ne').symm.isClosedEmbedding

/-- Endpoints away from the cut have representatives in the open interval used
by the generic-path theorem. -/
theorem circle_representative_mem_open (L a : ℝ) [Fact (0 < L)]
    (x : AddCircle L) (hx : x ≠ (a : AddCircle L)) :
    (AddCircle.equivIco L a x : ℝ) ∈ Ioo a (a+L) := by
  have h := (AddCircle.equivIco L a x).property
  refine ⟨lt_of_le_of_ne h.1 ?_,h.2⟩
  intro he
  apply hx
  have hh := AddCircle.coe_equivIco (p := L) (a := a) (y := x)
  rw [← he] at hh
  exact hh.symm

/-- Chunk 3 now applies directly to a closed source described by one fundamental
interval; the circle embedding and the real-parameter motion are both checked. -/
theorem closed_source_ordered_motion {n : ℕ} (hn : 4 ≤ n) (L a : ℝ) [Fact (0 < L)]
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (he : γ a = γ (a+L))
    (hi : InjOn γ (Ico a (a+L))) (hr : ∀ t ∈ Ioo a (a+L), sourceVelocity γ t ≠ 0)
    (u v : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a (a+L))
    (hv : v ∈ orderedParameterChamber n a (a+L))
    (huw : u ∉ coplanarityWalls γ n) (hvw : v ∉ coplanarityWalls γ n) :
    IsClosedEmbedding (closedSource L a γ) ∧
      Nonempty (SourceMotion γ (orderedParameterChamber n a (a+L)) u v) := by
  have hc : Continuous γ := continuous_pi (fun i =>
    continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
  exact ⟨closedSource_isClosedEmbedding L a γ hc.continuousOn he hi,
    ordered_fixed_source_motion hn γ hγ hplane a (a+L) (hi.mono Ioo_subset_Ico_self)
      hr u v hu hv huw hvw⟩

end
end KnotRemanence
