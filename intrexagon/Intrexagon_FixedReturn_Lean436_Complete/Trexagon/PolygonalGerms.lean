import TrexagonCompat
import TrexagonBandCore

namespace TrexagonTransfer.PlanarBand
open Set Metric Filter Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

noncomputable def PolyhedralAt (A : Set Space) (x : Space) : Prop :=
  ∃ P : Set Space, Polyhedral P ∧ ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ P

private theorem finite_poly_union {ι : Type*} (t : Finset ι) (A : ι → Set Space)
    (h : ∀ i ∈ t, Polyhedral (A i)) : Polyhedral (⋃ i ∈ t, A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using! (Polyhedral.empty : Polyhedral (∅ : Set Space))
  | @insert i t hi ih =>
    simpa using! (h i (Finset.mem_insert_self ..)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem polyhedral_of_compact_germs {K : Set Space} (compact : IsCompact K)
    (loc : ∀ x ∈ K, PolyhedralAt K x) : Polyhedral K := by
  classical
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have piece (x : K) : ∃ D : Set Space, Polyhedral D ∧ D ⊆ K ∧
      ∃ U : Set Space, IsOpen U ∧ x.val ∈ U ∧ K ∩ U ⊆ D := by
    obtain ⟨P,hP,near⟩ := loc x x.property
    have near' : ∀ᶠ z in 𝓝 (E x.val), E.symm z ∈ K ↔ E.symm z ∈ P :=
      (E.symm.continuous.tendsto (E x.val)).eventually (by simpa using! near)
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near'
    let Q := E ⁻¹' closedBall (E x.val) (r/2)
    let U := E ⁻¹' ball (E x.val) (r/2)
    have inQ : ∀ y ∈ Q, y ∈ K ↔ y ∈ P := by
      intro y hy
      have h := sub (closedBall_subset_ball (by linarith : r/2 < r) hy)
      simpa using! h
    refine ⟨P ∩ Q,hP.inter ((sup_cube_poly _ (by linarith : 0 ≤ r/2)).precomp E.toLinearMap),
      fun y hy => (inQ y hy.2).mpr hy.1,U,isOpen_ball.preimage E.continuous,
      (by change E x.val ∈ ball (E x.val) (r/2); exact mem_ball_self (by linarith)),?_⟩
    intro y hy
    have hQ : y ∈ Q := ball_subset_closedBall hy.2
    exact ⟨(inQ y hQ).mp hy.1,hQ⟩
  choose D hD subD U op here bounded using piece
  obtain ⟨t,cover⟩ := compact.elim_finite_subcover U op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,here ⟨x,hx⟩⟩)
  have eq : K = ⋃ i ∈ t, D i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi,hU⟩ := mem_iUnion₂.mp (cover hx)
      exact mem_iUnion₂.mpr ⟨i,hi,bounded i ⟨hx,hU⟩⟩
    · exact iUnion₂_subset fun i _ => subD i
  rw [eq]
  exact finite_poly_union t D (fun i _ => hD i)

end
end TrexagonTransfer.PlanarBand
