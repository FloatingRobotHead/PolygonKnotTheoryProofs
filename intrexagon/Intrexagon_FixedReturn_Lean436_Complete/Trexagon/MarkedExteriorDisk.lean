import TrexagonCompat
import MarkedDiskGluing

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

structure ExteriorDisk {J : (ℝ × ℂ) ≃ₜ Space} {K : Set Space} {A : Bool → CircleMap}
    (P : Presentation J K A) where
  map : ClosedDisk → Space
  embedded : IsEmbedding map
  boundary : range (map ∘ boundaryPoint) = chart J '' rim P.d
  meets_ball : range map ∩ chart J '' box P.d = chart J '' rim P.d
  avoids_arcs : Disjoint (range map) (range (P.strand false) ∪ range (P.strand true))

theorem Presentation.sphere_of_exterior_disk {J : (ℝ × ℂ) ≃ₜ Space} {K : Set Space}
    {A : Bool → CircleMap} (P : Presentation J K A) (D : ExteriorDisk P) :
    ∃ Q : UnitSphere → Space, IsEmbedding Q ∧
      range Q = (chart J '' disk P.d) ∪ range D.map ∧
      Disjoint (range Q) (range (A false) ∪ range (A true)) ∧
      ∀ q : Time × Time, J (coord q) ∈ range Q ↔ q.1.val = 1/2 := by
  obtain ⟨g,eg,ball,rimEq,clear,cross⟩ := P.physical_cross_disk
  let f : ClosedDisk → Space := g ∘ Subtype.val
  have ef : IsEmbedding f := eg.comp IsEmbedding.subtypeVal
  have full : range f = g '' closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩
  have bd : range (f ∘ boundaryPoint) = chart J '' rim P.d := by
    rw [←rimEq]
    ext x
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩
  have small : range f ⊆ chart J '' box P.d := by rw [full,ball]; exact image_mono inter_subset_left
  have both : range f ∩ range D.map = range (f ∘ boundaryPoint) := by
    apply subset_antisymm
    · intro x h
      rw [bd,←D.meets_ball]
      exact ⟨h.2,small h.1⟩
    · intro x h
      refine ⟨?_,?_⟩
      · obtain ⟨u,rfl⟩ := h; exact mem_range_self _
      · rw [bd,←D.meets_ball] at h; exact h.1
  obtain ⟨Q,eQ,cover⟩ := sphere_from_two_disks f D.map ef D.embedded (bd.trans D.boundary.symm) both
  have outerClear : Disjoint (range D.map) (range (A false) ∪ range (A true)) := by
    rw [P.split_filling]
    apply disjoint_union_right.mpr ⟨D.avoids_arcs,?_⟩
    apply disjoint_left.mpr
    rintro _ h ⟨p,⟨bp,cap⟩,rfl⟩
    have on : chart J p ∈ chart J '' rim P.d := D.meets_ball ▸ ⟨h,mem_image_of_mem _ bp⟩
    obtain ⟨w,hw,eq⟩ := on
    obtain rfl := (chart J).injective eq
    exact disjoint_left.mp (disk_clears_caps _) ⟨bp,hw.2⟩ cap
  refine ⟨Q,eQ,by rw [cover,full,ball],?_,?_⟩
  · rw [cover,full]; exact disjoint_union_left.mpr ⟨clear,outerClear⟩
  · intro q
    rw [cover,full]
    constructor
    · rintro (hit|outside)
      · exact (cross q).mp hit
      · have coreIn : core q ∈ box P.d :=
          interior_subset (box_interior P.d ▸ core_inside P.positive q)
        have eq : J (coord q) = chart J (core q) := congrArg J (material_core q).symm
        have on : J (coord q) ∈ chart J '' rim P.d :=
          D.meets_ball ▸ ⟨outside,eq ▸ mem_image_of_mem (chart J) coreIn⟩
        rw [eq,(chart J).injective.mem_set_image] at on
        exact on.2
    · exact fun hit => Or.inl ((cross q).mpr hit)

end
end TrexagonTransfer.MarkedBandBall
