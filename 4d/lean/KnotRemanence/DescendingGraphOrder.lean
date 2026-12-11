module

public import KnotRemanence.DescendingGraphAlignment
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.LocallyFinite

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- The height of the i-th graph in vertical order, with repetitions. -/
def sortedGraph {n : ℕ} (f : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  f (Tuple.sort (fun k => f k x) i) x

theorem sortedGraph_continuous {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (i : Fin n) : Continuous (sortedGraph f i) := by
  let U (σ : Equiv.Perm (Fin n)) : Set ℝ := {x | Monotone (fun k => f (σ k) x)}
  have closed (σ) : IsClosed (U σ) := by
    have he : U σ = ⋂ a, ⋂ b, ⋂ (_ : a ≤ b), {x | f (σ a) x ≤ f (σ b) x} := by
      ext x
      simp only [U,mem_setOf_eq,mem_iInter]
      exact ⟨fun h a b hab => h hab,fun h a b hab => h a b hab⟩
    rw [he]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (hf _) (hf _)
  apply (locallyFinite_of_finite U).continuous _ closed
  · intro σ
    apply (hf (σ i)).continuousOn.congr
    intro x hx
    have h := (Tuple.comp_sort_eq_comp_iff_monotone (f := fun k => f k x) (σ := σ)).mpr hx
    exact (congrFun h i).symm
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨_,Tuple.monotone_sort (fun k => f k x)⟩

/-- The endpoint of a plane isotopy can realize all marked graph
correspondences simultaneously whenever the two diagrams have the same
weak order on each vertical line. The order may change with x. -/
theorem fiberwise_graph_alignment {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (ho : ∀ x i k, f i x ≤ f k x ↔ g i x ≤ g k x) :
    ∃ H : AmbientIsotopy ProjectionPlane, (∀ t p, (H.homeomorph t p).1 = p.1) ∧
      ∀ i x, H.homeomorph 1 (x,f i x) = (x,g i x) := by
  let σ (x : ℝ) := Tuple.sort (fun k => f k x)
  have hgσ (x : ℝ) : Monotone (fun i => g (σ x i) x) :=
    fun i k hik => (ho x _ _).mp (Tuple.monotone_sort (fun k => f k x) hik)
  have hsort (i : Fin n) (x : ℝ) : sortedGraph g i x = g (σ x i) x :=
    (congrFun ((Tuple.comp_sort_eq_comp_iff_monotone (f := fun k => g k x) (σ := σ x)).mpr (hgσ x)) i).symm
  let R (x : ℝ) := 1 + ∑ i, (|f i x| + |g i x|)
  have hR : Continuous R := continuous_const.add
    (continuous_finsetSum _ (fun i _ => (hf i).abs.add (hg i).abs))
  have bnd (i : Fin n) (x : ℝ) : sortedGraph f i x ∈ Ioo (-R x) (R x) ∧
      sortedGraph g i x ∈ Ioo (-R x) (R x) := by
    rw [hsort]
    change f (σ x i) x ∈ _ ∧ _
    have hh := Finset.single_le_sum (f := fun i => |f i x|+|g i x|)
      (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ (σ x i))
    constructor <;> apply abs_lt.mp <;> dsimp [R] <;>
      linarith [abs_nonneg (f (σ x i) x),abs_nonneg (g (σ x i) x)]
  obtain ⟨H,hX,_,hm⟩ := ordered_graphs_ambient_alignment n (fun x => -R x) R hR.neg hR
    (sortedGraph f) (sortedGraph g) (sortedGraph_continuous f hf) (sortedGraph_continuous g hg)
    (fun i x => ⟨Ioo_subset_Icc_self (bnd i x).1,Ioo_subset_Icc_self (bnd i x).2⟩)
    (fun i x => ⟨iff_of_false (bnd i x).1.1.ne' (bnd i x).2.1.ne',
      iff_of_false (bnd i x).1.2.ne (bnd i x).2.2.ne⟩)
    (fun i k hik x => ⟨Tuple.monotone_sort (fun k => f k x) hik,Tuple.monotone_sort (fun k => g k x) hik⟩)
    (fun i k x => by
      rw [hsort,hsort,le_antisymm_iff,le_antisymm_iff]
      exact and_congr (ho x _ _) (ho x _ _))
  refine ⟨H,hX,fun i x => ?_⟩
  have h := hm ((σ x).symm i) x
  rw [hsort] at h
  change H.homeomorph 1 (x,f (σ x ((σ x).symm i)) x) = (x,g (σ x ((σ x).symm i)) x) at h
  simpa only [Equiv.apply_symm_apply] using h

end
end KnotRemanence
