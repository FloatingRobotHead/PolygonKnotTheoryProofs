import TrexagonCompat
import PhysicalBandFlatten
import RectangleBandPush

namespace Trefoil.Tangle
open Set
noncomputable section

private theorem flat_base_eq : flatBandBase=RectanglePush.base := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

private theorem flat_top_eq (q : Time) :
    range (fun z : Time => flatBand (z,q))=
      (fun z : ℝ => RectanglePush.point z q.val) '' Icc (0:ℝ) 1 := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

private theorem flat_side_eq (q z : Time) :
    (fun u : Time => flatBand (z,u)) '' Icc 0 q=
      (fun u : ℝ => RectanglePush.point z.val u) '' Icc (0:ℝ) q.val := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,⟨u.property.1,hu.2⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu.1,hu.2.trans q.property.2⟩,⟨hu.1,hu.2⟩,rfl⟩

private theorem flat_push_eq (q : Time) : flatBandPushedBase q=RectanglePush.upperBoundary q.val := by
  rw [flatBandPushedBase,flat_top_eq,flat_side_eq,flat_side_eq,RectanglePush.upperBoundary]
  rw [union_comm ((fun z : ℝ => RectanglePush.point z q.val) '' Icc (0:ℝ) 1)]
  rfl

theorem physical_band_disk_push
    (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (nonzero : k≠0)
    (q : Time) (outside : Set Space) {remote : Set Space}
    (closed : IsClosed remote)
    (clear : Disjoint (RectanglePush.rectangle q.val) remote)
    (covered : physicalBandFlatten box k nonzero '' outside⊆remote ∪ RectanglePush.baseTails) :
    AmbientIsotopicFixing outside (outside∪bandBase box k) (outside∪bandPushedBase box k q) := by
  obtain ⟨H,cf,ci,initial,fixed,last⟩ := RectanglePush.disk_push q.property closed clear
  have move : AmbientIsotopicFixing (physicalBandFlatten box k nonzero '' outside)
      flatBandBase (flatBandPushedBase q) := by
    rw [flat_base_eq,flat_push_eq]
    exact ⟨H,cf,ci,initial,fun t x hx => fixed t x (covered hx),last⟩
  exact physical_band_push_from_flat box k nonzero q outside move

end
end Trefoil.Tangle
