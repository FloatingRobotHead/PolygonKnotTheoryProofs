import TrexagonCompat
import CategoryTransfer
import Mathlib.Topology.Compactness.LocallyFinite

namespace TrexagonTransfer.SourceText
open Set Topology Trefoil Trefoil.Tangle PlanarBand.Direct

noncomputable def LocallyFiniteTriangles (D : Set Space) : Prop :=
  ∃ (ι : Type) (v : ι → Fin 3 → Space),
    LocallyFinite (fun i => convexHull ℝ (range (v i))) ∧
    (∀ i, AffineIndependent ℝ (v i)) ∧
    (∀ i j, convexHull ℝ (range (v i)) ∩ convexHull ℝ (range (v j)) =
      convexHull ℝ (range (v i) ∩ range (v j))) ∧
    D = ⋃ i, convexHull ℝ (range (v i))

theorem locallyFiniteTriangles_iff_of_compact {D : Set Space} (compact : IsCompact D) :
    LocallyFiniteTriangles D ↔ FiniteTriangles D := by
  classical
  constructor
  · rintro ⟨ι,v,loc,aff,faces,cover⟩
    let cell (i : ι) := convexHull ℝ (range (v i))
    have hits (i : ι) : (cell i ∩ D).Nonempty := by
      have vertex : v i 0 ∈ cell i := subset_convexHull ℝ _ (mem_range_self _)
      exact ⟨_,vertex,cover ▸ mem_iUnion.mpr ⟨i,vertex⟩⟩
    have finite : (univ : Set ι).Finite := by
      apply (loc.finite_nonempty_inter_compact compact).subset
      exact fun i _ => hits i
    letI : Fintype ι := fintypeOfFiniteUniv finite
    let e := (Fintype.equivFin ι).symm
    refine ⟨_,fun j => v (e j),fun j => aff _,fun i j => faces _ _,?_⟩
    rw [cover]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i,h⟩ => ⟨e.symm i,by simpa using! h⟩,fun ⟨j,h⟩ => ⟨e j,h⟩⟩
  · rintro ⟨n,v,aff,faces,cover⟩
    exact ⟨Fin n,v,locallyFinite_of_finite _,aff,faces,cover⟩

noncomputable def HarroldInBing : Prop :=
  ∀ K : Set Space, SimplePolygon K → TopologicalDiskBoundary K →
    ∃ f : PlaneDisk → Space, IsEmbedding f ∧ f '' diskRim = K ∧
      LocallyFiniteTriangles (range f)

theorem harrold_finite_iff : HarroldInBing ↔ HarroldDisk := by
  constructor <;> intro h K polygon bounds <;>
    obtain ⟨f,ef,rim,tri⟩ := h K polygon bounds
  · exact ⟨f,ef,rim,(locallyFiniteTriangles_iff_of_compact (isCompact_range ef.continuous)).mp tri⟩
  · exact ⟨f,ef,rim,(locallyFiniteTriangles_iff_of_compact (isCompact_range ef.continuous)).mpr tri⟩

end TrexagonTransfer.SourceText
