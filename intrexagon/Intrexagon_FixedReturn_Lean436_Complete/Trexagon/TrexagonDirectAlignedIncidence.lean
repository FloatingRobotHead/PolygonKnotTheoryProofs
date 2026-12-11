import TrexagonCompat
import AlignedSpectatorClearance
import Trefoil.Statement

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set

theorem private_intersection {B : Space} {S T I O : Set Space}
    (hI : Disjoint (AlignedCut.sweep B I) (T ∪ O))
    (hO : Disjoint (AlignedCut.sweep B S) O) :
    (T ∪ O) ∩ AlignedCut.sweep B (S ∪ I) = T ∩ AlignedCut.sweep B S := by
  have sweep_union : AlignedCut.sweep B (S ∪ I) = AlignedCut.sweep B S ∪ AlignedCut.sweep B I := by
    ext x; constructor
    · rintro ⟨v,hv,y,hy,e⟩
      rcases hy with h|h
      · exact .inl ⟨v,hv,y,h,e⟩
      · exact .inr ⟨v,hv,y,h,e⟩
    · rintro (⟨v,hv,y,hy,e⟩|⟨v,hv,y,hy,e⟩)
      · exact ⟨v,hv,y,Or.inl hy,e⟩
      · exact ⟨v,hv,y,Or.inr hy,e⟩
  rw [sweep_union]
  ext x
  constructor
  · rintro ⟨h,hs|hi⟩
    · rcases h with ht|ho
      · exact ⟨ht,hs⟩
      · exact (Set.disjoint_left.mp hO hs ho).elim
    · exact (Set.disjoint_left.mp hI hi h).elim
  · rintro ⟨ht,hs⟩
    exact ⟨Or.inl ht,Or.inl hs⟩

theorem collision_off_line {A B : Space} {T S : Set Space}
    (early : ∀ v : ℝ, edge A B v ∈ T → v=0)
    (late : ∀ v : ℝ, edge A B v ∈ S → v=1) :
    Disjoint (T ∩ AlignedCut.sweep B S) (range (edge A B)) := by
  apply Set.disjoint_right.mpr
  rintro _ ⟨v,rfl⟩ ⟨hT,u,hu,x,hx,eq⟩
  have hv := early v hT
  have same : edge A B v = edge B x u := eq
  by_cases uz : u=0
  · have eb : edge A B v=B := by simpa only [uz,edge,sub_zero,one_smul,zero_smul,add_zero] using! same
    have bT : B∈T := eb ▸ hT
    have z := early 1 (by simpa [edge] using! bT)
    norm_num at z
  · have e : u • (x-B) = (1-v) • (A-B) := by
      calc
        u • (x-B) = edge B x u-B := by unfold edge; module
        _ = edge A B v-B := by rw [same]
        _ = (1-v) • (A-B) := by unfold edge; module
    have back : x=edge A B (1-(1-v)/u) := by
      calc
        x = B + u⁻¹ • (u • (x-B)) := by rw [smul_smul,inv_mul_cancel₀ uz,one_smul]; abel
        _ = B + ((1-v)/u) • (A-B) := by rw [e,smul_smul,div_eq_inv_mul]
        _ = edge A B (1-(1-v)/u) := by unfold edge; module
    have one := late (1-(1-v)/u) (back ▸ hx)
    have zero : (1-v)/u=0 := by linarith
    have : 1-v=0 := (div_eq_zero_iff.mp zero).resolve_right uz
    linarith

end Trefoil.OneHole.Extraction.DirectAligned
