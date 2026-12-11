import TrexagonCompat
import Trefoil.Ambient
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Restoring finitely many private graph cuts

Private cuts can be restored together because each local homeomorphism fixes
the original arc and chord of every other cut. The finite composition fixes
any common fixedSet set. If each local motion fixes a neighborhood of the
return, the composition fixes one neighborhood of the entire return as well.
-/

namespace Trefoil.Intrexagon.FiniteRestoration
open Set Filter
open scoped Topology

variable {ι E : Type*} [TopologicalSpace E]

/-- Compose finitely many private restorations, retaining each individual
chord-to-arc image and every point in the protected set. -/
theorem compose_private_restorations (F : Finset ι) (A B : ι → Set E)
    (J : ι → E ≃ₜ E) {fixedSet : Set E}
    (fix : ∀ i ∈ F, ∀ x ∈ fixedSet, J i x=x)
    (other : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ x ∈ A j ∪ B j, J i x=x)
    (image : ∀ i ∈ F, J i '' B i=A i) :
    ∃ H : E ≃ₜ E, (∀ x ∈ fixedSet, H x=x) ∧ ∀ i ∈ F, H '' B i=A i := by
  classical
  induction F using Finset.induction_on generalizing fixedSet with
  | empty => exact ⟨Homeomorph.refl E,by simp,by simp⟩
  | @insert i F outside ih =>
    have fi : i ∈ insert i F := Finset.mem_insert_self _ _
    have each (j) (hj : j ∈ F) : j ∈ insert i F := Finset.mem_insert_of_mem hj
    have ji (j) (hj : j ∈ F) : j ≠ i := fun eq => outside (eq ▸ hj)
    obtain ⟨H,fixed,images⟩ := ih
      (fixedSet := fixedSet ∪ (A i ∪ B i))
      (fun j hj x hx => hx.elim (fix j (each j hj) x)
        (other j (each j hj) i fi (ji j hj) x))
      (fun j hj k hk => other j (each j hj) k (each k hk))
      (fun j hj => image j (each j hj))
    refine ⟨H.trans (J i),?_,?_⟩
    · intro x hx
      change J i (H x)=x
      rw [fixed x (Or.inl hx),fix i fi x hx]
    · intro j hj
      change (J i ∘ H) '' B j=A j
      rw [image_comp]
      rcases Finset.mem_insert.mp hj with eq | hj
      · subst j
        have same : H '' B i=B i := by
          calc
            _ = id '' B i := image_congr (fun x hx => fixed x (Or.inr (Or.inr hx)))
            _ = B i := image_id _
        rw [same,image i fi]
      · rw [images j hj]
        calc
          _ = id '' A j := image_congr (fun x hx =>
            other i fi j (each j hj) (ji j hj).symm x (Or.inl hx))
          _ = A j := image_id _

/-- Individual chord images give the image of the whole restored trace,
including any retained base set that the homeomorphism fixes. -/
theorem image_restored_trace (F : Finset ι) (A B : ι → Set E)
    (H : E ≃ₜ E) {S : Set E} (fixed : ∀ x ∈ S, H x=x)
    (images : ∀ i ∈ F, H '' B i=A i) :
    H '' (S ∪ ⋃ i ∈ F, B i)=S ∪ ⋃ i ∈ F, A i := by
  have base : H '' S=S := by
    calc
      _ = id '' S := image_congr fixed
      _ = S := image_id _
  rw [image_union,base,image_iUnion]
  congr 1
  apply iUnion_congr
  intro i
  rw [image_iUnion]
  apply iUnion_congr
  intro hi
  exact images i hi

/-- Private restoration preserves a fixed neighborhood of the return.
The same homeomorphism restores every chord individually and therefore works
for any retained base subset of `S`. -/
theorem compose_private_restorations_near (F : Finset ι) (A B : ι → Set E)
    (J : ι → E ≃ₜ E) {S T : Set E}
    (fix : ∀ i ∈ F, ∀ x ∈ S, J i x=x)
    (near : ∀ i ∈ F, ∀ᶠ x in 𝓝ˢ T, J i x=x)
    (other : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ x ∈ A j ∪ B j, J i x=x)
    (image : ∀ i ∈ F, J i '' B i=A i) :
    ∃ H : E ≃ₜ E, (∀ x ∈ S, H x=x) ∧
      (∀ᶠ x in 𝓝ˢ T, H x=x) ∧
      (∀ i ∈ F, H '' B i=A i) ∧
      ∀ U ⊆ S, H '' (U ∪ ⋃ i ∈ F, B i)=U ∪ ⋃ i ∈ F, A i := by
  let common := {x | ∀ i ∈ F, J i x=x}
  have neighborhood : ∀ᶠ x in 𝓝ˢ T, x ∈ common := (eventually_all_finset F).mpr near
  obtain ⟨H,fixed,images⟩ := compose_private_restorations F A B J
    (fixedSet := S ∪ common)
    (fun i hi x hx => hx.elim (fix i hi x) (fun h => h i hi)) other image
  refine ⟨H,fun x hx => fixed x (Or.inl hx),?_,images,?_⟩
  · exact neighborhood.mono (fun x hx => fixed x (Or.inr hx))
  · intro U subset
    exact image_restored_trace F A B H (fun x hx => fixed x (Or.inl (subset hx))) images

/-- Fixing a positive closed thickening is a uniform fixed-neighborhood
statement, suitable for `compose_private_restorations_near`. -/
theorem fixed_near_of_cthickening {M : Type*} [PseudoMetricSpace M]
    {J : M → M} {T : Set M} {δ : ℝ} (positive : 0 < δ)
    (fix : ∀ x ∈ Metric.cthickening δ T, J x=x) :
    ∀ᶠ x in 𝓝ˢ T, J x=x := by
  have near : ∀ᶠ x in 𝓝ˢ T, x ∈ Metric.cthickening δ T :=
    Metric.cthickening_mem_nhdsSet T positive
  exact near.mono fix

end Trefoil.Intrexagon.FiniteRestoration
