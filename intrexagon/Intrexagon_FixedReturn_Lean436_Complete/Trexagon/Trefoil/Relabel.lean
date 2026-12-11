import TrexagonCompat
import Trefoil.Families

namespace Trefoil
open Set Cone

private theorem mem_polygon_iff {w : Fin 6 → Space} {x : Space} :
    x ∈ range (polygonMap w) ↔ ∃ i : Fin 6, ∃ s ∈ Icc (0:ℝ) 1, edge (w i) (w (i+1)) s = x := by
  constructor
  · rintro ⟨⟨i,s⟩,rfl⟩
    exact ⟨i,s.val,⟨s.property.1,s.property.2.le⟩,rfl⟩
  · rintro ⟨i,s,hs,rfl⟩
    rcases lt_or_eq_of_le hs.2 with lt | rfl
    · exact ⟨(i,⟨s,hs.1,lt⟩),rfl⟩
    · exact ⟨(i+1,⟨0,by constructor <;> norm_num⟩),by simp [polygonMap,edge]⟩

theorem polygon_range_reverse (w : Fin 6 → Space) :
    range (polygonMap (fun i => w (-i))) = range (polygonMap w) := by
  have sub (v : Fin 6 → Space) : range (polygonMap (fun i => v (-i))) ⊆ range (polygonMap v) := by
    intro x h
    obtain ⟨i,s,hs,rfl⟩ := mem_polygon_iff.mp h
    refine mem_polygon_iff.mpr ⟨-(i+1),1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
    have e : -(i+1)+1 = -i := by abel
    simp [e,edge,add_comm]
  exact Subset.antisymm (sub w) (by simpa using! sub (fun i => w (-i)))

theorem polygon_range_rotate (w : Fin 6 → Space) (k : Fin 6) :
    range (polygonMap (fun i => w (i+k))) = range (polygonMap w) := by
  have sub (v : Fin 6 → Space) (j : Fin 6) :
      range (polygonMap (fun i => v (i+j))) ⊆ range (polygonMap v) := by
    rintro _ ⟨⟨i,s⟩,rfl⟩
    exact ⟨(i+j,s),by simp [polygonMap,add_right_comm]⟩
  exact Subset.antisymm (sub w k) (by simpa using! sub (fun i => w (i+k)) (-k))

end Trefoil
