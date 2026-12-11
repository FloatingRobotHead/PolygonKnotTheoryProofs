module

public import KnotRemanence.EmbeddingIsotopy
public import KnotRemanence.ClosedSourceEmbedding

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- A continuous family of ambient homeomorphisms starting at the identity.
Both the forward and inverse evaluations are jointly continuous. -/
structure AmbientIsotopy (Y : Type*) [TopologicalSpace Y] where
  homeomorph : unitInterval → Y ≃ₜ Y
  continuous : Continuous (fun z : unitInterval × Y => homeomorph z.1 z.2)
  continuous_symm : Continuous (fun z : unitInterval × Y => (homeomorph z.1).symm z.2)
  start : homeomorph 0 = Homeomorph.refl Y

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def AmbientIsotopy.refl (Y : Type*) [TopologicalSpace Y] : AmbientIsotopy Y where
  homeomorph _ := Homeomorph.refl Y
  continuous := continuous_snd
  continuous_symm := continuous_snd
  start := rfl

def AmbientIsotopy.symm (H : AmbientIsotopy Y) : AmbientIsotopy Y where
  homeomorph t := (H.homeomorph t).symm
  continuous := H.continuous_symm
  continuous_symm := H.continuous
  start := by rw [H.start]; rfl

/-- Pointwise composition connects the identity to the composite endpoint map. -/
def AmbientIsotopy.trans (H G : AmbientIsotopy Y) : AmbientIsotopy Y where
  homeomorph t := (H.homeomorph t).trans (G.homeomorph t)
  continuous := G.continuous.comp (continuous_fst.prodMk H.continuous)
  continuous_symm := H.continuous_symm.comp (continuous_fst.prodMk G.continuous_symm)
  start := by rw [H.start,G.start]; rfl

/-- Restricting an actual ambient isotopy gives an isotopy through embeddings.
The converse is not built into this definition. -/
def AmbientIsotopy.restrict (H : AmbientIsotopy Y) (f : X → Y) (hf : IsEmbedding f) :
    EmbeddingIsotopy f (H.homeomorph 1 ∘ f) where
  map t x := H.homeomorph t (f x)
  continuous := H.continuous.comp (continuous_fst.prodMk (hf.continuous.comp continuous_snd))
  source := by funext x; rw [H.start]; rfl
  target := rfl
  embedding t := (H.homeomorph t).isEmbedding.comp hf

/-- Ambient isotopy of parametrized embeddings, preserving the parametrization. -/
def AmbientRelated (f g : X → Y) : Prop :=
  ∃ H : AmbientIsotopy Y, ∀ x, H.homeomorph 1 (f x) = g x

omit [TopologicalSpace X] in
theorem ambientRelated_refl (f : X → Y) : AmbientRelated f f :=
  ⟨AmbientIsotopy.refl Y, fun _ => rfl⟩

omit [TopologicalSpace X] in
theorem ambientRelated_symm {f g : X → Y} (h : AmbientRelated f g) : AmbientRelated g f := by
  obtain ⟨H,hH⟩ := h
  refine ⟨H.symm,fun x => ?_⟩
  change (H.homeomorph 1).symm (g x) = f x
  rw [← hH x]
  exact (H.homeomorph 1).symm_apply_apply (f x)

omit [TopologicalSpace X] in
theorem ambientRelated_trans {f g h : X → Y}
    (hfg : AmbientRelated f g) (hgh : AmbientRelated g h) : AmbientRelated f h := by
  obtain ⟨H,hH⟩ := hfg
  obtain ⟨G,hG⟩ := hgh
  exact ⟨H.trans G, fun x => by change G.homeomorph 1 (H.homeomorph 1 (f x)) = h x; rw [hH x,hG x]⟩

theorem ambientRelated_isEmbedding {f g : X → Y} (h : AmbientRelated f g)
    (hf : IsEmbedding f) : IsEmbedding g := by
  obtain ⟨H,hH⟩ := h
  have he : g = H.homeomorph 1 ∘ f := funext (fun x => (hH x).symm)
  rw [he]
  exact (H.homeomorph 1).isEmbedding.comp hf

/-- Parametrized topological knots use the actual unit circle and ambient R³. -/
def ParametrizedKnot := {f : Circle → (Fin 3 → ℝ) // IsEmbedding f}

def parametrizedKnotSetoid : Setoid ParametrizedKnot where
  r f g := AmbientRelated f.val g.val
  iseqv := ⟨fun f => ambientRelated_refl f.val,
    fun h => ambientRelated_symm h, fun h₁ h₂ => ambientRelated_trans h₁ h₂⟩

/-- No unproved extension theorem enters this quotient. -/
def ParametrizedKnotType := Quotient parametrizedKnotSetoid

def sourceKnot (L a : ℝ) [Fact (0 < L)] (γ : ℝ → Fin 3 → ℝ)
    (hc : ContinuousOn γ (Icc a (a+L))) (he : γ a = γ (a+L))
    (hi : InjOn γ (Ico a (a+L))) : ParametrizedKnot :=
  ⟨unitCircleSource L a γ, (unitCircleSource_isClosedEmbedding L a γ hc he hi).isEmbedding⟩

/-- Equality of knot-type classes follows from a proved ambient isotopy. -/
theorem parametrizedKnotType_eq {f g : ParametrizedKnot} (h : AmbientRelated f.val g.val) :
    Quotient.mk parametrizedKnotSetoid f = Quotient.mk parametrizedKnotSetoid g :=
  Quotient.sound h

end
end KnotRemanence
