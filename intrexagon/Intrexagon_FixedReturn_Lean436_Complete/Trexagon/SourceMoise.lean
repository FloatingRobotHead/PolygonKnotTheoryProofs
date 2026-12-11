import TrexagonCompat
import PublishedBand

namespace TrexagonTransfer.SourceText
open Set Metric Topology Trefoil PlanarBand PlanarBand.Direct
noncomputable section

noncomputable def PolyhedralMapAt {U : Set Space} (f : U → Space) (x : U) : Prop :=
  ∃ (N : Set Space) (n : ℕ) (C : Fin n → Set Space) (L : Fin n → Space →ᵃ[ℝ] Space),
    IsOpen N ∧ x.val ∈ N ∧ N ⊆ U ∧ N ⊆ ⋃ i, C i ∧ (∀ i, Polyhedral (C i)) ∧
      ∀ i (y : U), y.val ∈ N ∩ C i → f y = L i y.val

noncomputable def MoiseInBing : Prop :=
  ∀ (U : Set Space), IsOpen U → ∀ (h : U → Space), IsEmbedding h →
    ∀ (ε : U → ℝ), Continuous ε → (∀ x, 0 ≤ ε x) →
      ∃ v : U ≃ₜ range h,
        (∀ x, 0 < ε x → PolyhedralMapAt (fun y => (v y).val) x) ∧
        ∀ x, dist (h x) (v x).val ≤ ε x

theorem whole_space_of_moise (src : MoiseInBing) : MoiseTheorem := by
  intro T ε cε pos
  let E := coordinateMap.toHomeomorph
  let T' := T.trans E.symm
  let D := Homeomorph.Set.univ Space
  let h : ↥(univ : Set Space) → Space := T' ∘ D
  have emb : IsEmbedding h := T'.isEmbedding.comp D.isEmbedding
  obtain ⟨v,pl,near⟩ := src univ isOpen_univ h emb (ε ∘ D) (cε.comp D.continuous)
    (fun x => (pos _).le)
  have onto : range h = univ := (T'.surjective.comp D.surjective).range_eq
  let cod := (Homeomorph.setCongr onto).trans D
  let V := ((D.symm.trans v).trans cod).trans E
  refine ⟨V,?_,?_⟩
  · intro x
    obtain ⟨N,n,C,L,op,inside,_,cover,pc,onC⟩ := pl (D.symm x) (pos _)
    refine ⟨N,n,C,fun i => coordinateMap.toLinearMap.toAffineMap.comp (L i),
      op,inside,cover,pc,?_⟩
    intro i y hy
    exact congrArg coordinateMap (onC i (D.symm y) hy)
  · intro x
    have bound := near (D.symm x)
    change dist (T' x) (v (D.symm x)).val ≤ ε x at bound
    change dist (coordinateMap.symm (coordinateMap (v (D.symm x)).val)) (T' x) ≤ ε x
    rw [ContinuousLinearEquiv.symm_apply_apply,dist_comm]
    exact bound

end
end TrexagonTransfer.SourceText
