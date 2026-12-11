module

public import KnotRemanence.AmbientIsotopy
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
namespace KnotRemanence
open Set Filter Topology Function
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

omit [CompleteSpace E] [Nontrivial E] in
/-- A displacement smaller than the identity in Lipschitz norm is a globally
invertible perturbation, with no differentiability requirement. -/
theorem smallDisplacement_approximates {k : ℝ≥0} (u : E → E) (hu : LipschitzWith k u) :
    ApproximatesLinearOn (fun x => x + u x) (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap
      univ k := by
  intro x _ y _
  have he : x + u x - (y + u y) - (x-y) = u x - u y := by abel
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, he] using
    (lipschitzWith_iff_norm_sub_le.mp hu x y)

def smallDisplacementHomeomorph {k : ℝ≥0} (hk : k < 1) (u : E → E)
    (hu : LipschitzWith k u) : E ≃ₜ E :=
  (smallDisplacement_approximates u hu).toHomeomorph _ (Or.inr (by simpa using hk))

theorem smallDisplacementHomeomorph_apply {k : ℝ≥0} (hk : k < 1) (u : E → E)
    (hu : LipschitzWith k u) (x : E) : smallDisplacementHomeomorph hk u hu x = x + u x := rfl

/-- The inverse is the unique fixed point of the corresponding contraction. -/
theorem smallDisplacement_inverse_fixed {k : ℝ≥0} (hk : k < 1) (u : E → E)
    (hu : LipschitzWith k u) (y : E) :
    IsFixedPt (fun x => y-u x) ((smallDisplacementHomeomorph hk u hu).symm y) := by
  have h := (smallDisplacementHomeomorph hk u hu).apply_symm_apply y
  rw [smallDisplacementHomeomorph_apply] at h
  change y - u ((smallDisplacementHomeomorph hk u hu).symm y) = _
  exact (eq_sub_iff_add_eq.mpr h).symm

/-- Uniformly small Lipschitz displacements have jointly continuous inverses,
even when the time parameter is only topological. -/
theorem smallDisplacement_inverse_continuous {T : Type*} [TopologicalSpace T]
    {k : ℝ≥0} (hk : k < 1) (u : T → E → E)
    (hu : Continuous (fun z : T × E => u z.1 z.2))
    (hl : ∀ t, LipschitzWith k (u t)) :
    Continuous (fun z : T × E => (smallDisplacementHomeomorph hk (u z.1) (hl z.1)).symm z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let v : T × E → E := fun w => (smallDisplacementHomeomorph hk (u w.1) (hl w.1)).symm w.2
  change ContinuousAt v z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc (w : T × E) : ContractingWith k (fun x => w.2 - u w.1 x) :=
    ⟨hk,by simpa using (LipschitzWith.const w.2).sub (hl w.1)⟩
  have hb (w : T × E) : dist (v w) (v z) ≤ dist (v z) (w.2 - u w.1 (v z)) / (1-(k:ℝ)) := by
    rw [dist_comm (v w)]
    exact (hc w).dist_le_of_fixedPoint (v z) (smallDisplacement_inverse_fixed hk _ (hl w.1) w.2)
  have hf : z.2-u z.1 (v z) = v z := smallDisplacement_inverse_fixed hk _ (hl z.1) z.2
  have hbound : Tendsto (fun w : T × E => dist (v z) (w.2-u w.1 (v z)) / (1-(k:ℝ)))
      (𝓝 z) (𝓝 0) := by
    have hcont : Continuous (fun w : T × E => dist (v z) (w.2-u w.1 (v z)) / (1-(k:ℝ))) :=
      (continuous_const.dist (continuous_snd.sub
        (hu.comp (continuous_fst.prodMk continuous_const)))).div_const _
    simpa only [hf,dist_self,zero_div] using (hcont.continuousAt (x := z)).tendsto
  exact squeeze_zero (fun w => dist_nonneg) hb hbound

/-- A proved ambient isotopy from continuous uniformly small displacements. -/
def smallDisplacementAmbientIsotopy {k : ℝ≥0} (hk : k < 1)
    (u : unitInterval → E → E)
    (hu : Continuous (fun z : unitInterval × E => u z.1 z.2))
    (hl : ∀ t, LipschitzWith k (u t)) (h0 : ∀ x, u 0 x = 0) : AmbientIsotopy E where
  homeomorph t := smallDisplacementHomeomorph hk (u t) (hl t)
  continuous := continuous_snd.add hu
  continuous_symm := smallDisplacement_inverse_continuous hk u hu hl
  start := by ext x; change x + u 0 x = x; rw [h0,add_zero]

/-- Once a small displacement extending a motion on the knot is supplied,
its endpoint maps represent the same ambient knot type. -/
theorem ambientRelated_of_smallDisplacement {X : Type*} {f g : X → E}
    {k : ℝ≥0} (hk : k < 1) (u : unitInterval → E → E)
    (hu : Continuous (fun z : unitInterval × E => u z.1 z.2))
    (hl : ∀ t, LipschitzWith k (u t)) (h0 : ∀ x, u 0 x = 0)
    (h1 : ∀ x, f x + u 1 (f x) = g x) : AmbientRelated f g :=
  ⟨smallDisplacementAmbientIsotopy hk u hu hl h0,h1⟩

/-- Any Lipschitz displacement of constant below one on a subset of R³ extends
through straight interpolation to a genuine ambient isotopy. The extension is
constructed by Mathlib's coordinatewise Lipschitz extension theorem. -/
theorem exists_ambient_extension_small_displacement
    (s : Set (Fin 3 → ℝ)) (d : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {k : ℝ≥0} (hk : k < 1) (hd : LipschitzOnWith k d s) :
    ∃ H : AmbientIsotopy (Fin 3 → ℝ), ∀ t x, x ∈ s →
      H.homeomorph t x = x + (t : ℝ) • d x := by
  obtain ⟨e,he,heq⟩ := hd.extend_pi
  have hl (t : unitInterval) : LipschitzWith k (fun x => (t : ℝ) • e x) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    calc
      (t : ℝ) * ‖e x-e y‖ ≤ 1 * ‖e x-e y‖ :=
        mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
      _ ≤ (k : ℝ) * ‖x-y‖ := by
        simpa only [one_mul] using (lipschitzWith_iff_norm_sub_le.mp he x y)
  let H := smallDisplacementAmbientIsotopy hk (fun t x => (t : ℝ) • e x)
    (continuous_fst.subtype_val.smul (he.continuous.comp continuous_snd)) hl
    (fun x => by simp)
  refine ⟨H,fun t x hx => ?_⟩
  change x + (t : ℝ) • e x = x + (t : ℝ) • d x
  rw [← heq hx]

/-- A quantitative criterion for ambient equivalence, requiring a small
Lipschitz displacement only on the original embedded image. -/
theorem ambientRelated_of_displacement_on_image {X : Type*}
    (f : X → Fin 3 → ℝ) (d : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {k : ℝ≥0} (hk : k < 1) (hd : LipschitzOnWith k d (range f)) :
    AmbientRelated f (fun x => f x + d (f x)) := by
  obtain ⟨H,hH⟩ := exists_ambient_extension_small_displacement (range f) d hk hd
  refine ⟨H,fun x => ?_⟩
  simpa using hH 1 (f x) (mem_range_self x)

/-- A directly checkable relative-displacement bound produces an ambient
isotopy realizing the complete straight interpolation between two maps. -/
theorem exists_ambient_linear_interpolation {X : Type*}
    (f g : X → Fin 3 → ℝ) (hf : Function.Injective f) {k : ℝ≥0} (hk : k < 1)
    (hbound : ∀ x y, ‖(g x-f x)-(g y-f y)‖ ≤ (k : ℝ) * ‖f x-f y‖) :
    ∃ H : AmbientIsotopy (Fin 3 → ℝ), ∀ t x,
      H.homeomorph t (f x) = (1-(t : ℝ)) • f x + (t : ℝ) • g x := by
  let d : (Fin 3 → ℝ) → (Fin 3 → ℝ) := Function.extend f (fun x => g x-f x) 0
  have he (x : X) : d (f x) = g x-f x := hf.extend_apply _ _ x
  have hd : LipschitzOnWith k d (range f) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    simpa only [dist_eq_norm,he] using hbound x y
  obtain ⟨H,hH⟩ := exists_ambient_extension_small_displacement (range f) d hk hd
  refine ⟨H,fun t x => ?_⟩
  rw [hH t (f x) (mem_range_self x),he,smul_sub,sub_smul,one_smul]
  abel

theorem ambientRelated_of_relative_displacement {X : Type*}
    (f g : X → Fin 3 → ℝ) (hf : Function.Injective f) {k : ℝ≥0} (hk : k < 1)
    (hbound : ∀ x y, ‖(g x-f x)-(g y-f y)‖ ≤ (k : ℝ) * ‖f x-f y‖) :
    AmbientRelated f g := by
  obtain ⟨H,hH⟩ := exists_ambient_linear_interpolation f g hf hk hbound
  exact ⟨H,fun x => by simpa using hH 1 x⟩

/-- Polygon-specific endpoint application of the ambient-extension theorem.
The quantitative displacement estimate is explicit and remains to be derived
uniformly from nearby vertex positions in the full extension argument. -/
theorem CyclicPolygon.ambientRelated_of_relative_displacement
    {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    (P : CyclicPolygon I (Fin 3 → ℝ)) (hp : P.HasSimpleEdges) (q : I → Fin 3 → ℝ)
    {k : ℝ≥0} (hk : k < 1)
    (hbound : ∀ x y : CyclicEdgeDomain P.next,
      ‖((P.withPoints q).realization x-P.realization x)-
        ((P.withPoints q).realization y-P.realization y)‖ ≤
        (k : ℝ) * ‖P.realization x-P.realization y‖) :
    AmbientRelated P.realization (P.withPoints q).realization :=
  KnotRemanence.ambientRelated_of_relative_displacement P.realization (P.withPoints q).realization
    (P.realization_injective hp) hk hbound

end
end KnotRemanence
