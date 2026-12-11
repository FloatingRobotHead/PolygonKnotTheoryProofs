import TrexagonCompat
import RegularSameSide

namespace Trefoil.RegularResolution
open Set
open scoped Topology

noncomputable section

structure GraphChange where
  box : (ℝ × ℂ) ≃ₜ Space
  p : C(Time,ℂ)
  q : C(Time,ℂ)
  P : C(Time,ℂ)
  Q : C(Time,ℂ)
  inside : ∀ z, ‖p z‖ < 1 ∧ ‖q z‖ < 1 ∧ ‖P z‖ < 1 ∧ ‖Q z‖ < 1
  separate : ∀ z, ∃ L : ℂ →ₗ[ℝ] ℝ,
    0 < L (q z-p z) ∧ 0 < L (Q z-P z)
  ends : ∀ z, z=0 ∨ z=1 → p z=P z ∧ q z=Q z

def GraphChange.before (C : GraphChange) : Set Space :=
  graphStrand C.box C.p ∪ graphStrand C.box C.q

def GraphChange.after (C : GraphChange) : Set Space :=
  graphStrand C.box C.P ∪ graphStrand C.box C.Q

private theorem restrict_fixed {fixed small S T : Set Space}
    (h : AmbientIsotopicFixing fixed S T) (sub : small ⊆ fixed) :
    AmbientIsotopicFixing small S T := by
  obtain ⟨H,cf,ci,start,fix,stop⟩ := h
  exact ⟨H,cf,ci,start,fun t x hx => fix t x (sub hx),stop⟩

theorem GraphChange.attached (C : GraphChange) (E : Set Space)
    (outside : E ⊆ cylinderExterior C.box) :
    AmbientIsotopicFixing E (E ∪ C.before) (E ∪ C.after) := by
  have localMotion := same_side_attached_graphs C.box C.p C.q C.P C.Q E outside
    C.inside C.separate C.ends
  exact restrict_fixed (by simpa only [GraphChange.before,GraphChange.after,union_assoc]
    using! localMotion) outside

theorem finite_graph_changes {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (C : ι → GraphChange) (E : Set Space)
    (outside : ∀ i ∈ s, E ⊆ cylinderExterior (C i).box)
    (disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (C j).before ∪ (C j).after ⊆ cylinderExterior (C i).box) :
    AmbientIsotopicFixing E
      (E ∪ ⋃ i ∈ s, (C i).before) (E ∪ ⋃ i ∈ s, (C i).after) := by
  induction s using Finset.induction_on generalizing E with
  | empty => simpa using! AmbientIsotopicFixing.refl E E
  | @insert i s ni ih =>
    have hi : i ∈ insert i s := Finset.mem_insert_self ..
    let L := ⋃ j ∈ s, (C j).before
    let R := ⋃ j ∈ s, (C j).after
    have sourceOutside : E ∪ L ⊆ cylinderExterior (C i).box := by
      intro x hx
      rcases hx with h|h
      · exact outside i hi h
      · obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp h
        exact disjoint i hi j (Finset.mem_insert_of_mem hj)
          (fun eq => ni (eq ▸ hj)) (Or.inl xj)
    have first := restrict_fixed ((C i).attached (E ∪ L) sourceOutside)
      (subset_union_left : E ⊆ E ∪ L)
    have second := ih (E ∪ (C i).after)
      (fun j hj x hx => by
        rcases hx with h|h
        · exact outside j (Finset.mem_insert_of_mem hj) h
        · exact disjoint j (Finset.mem_insert_of_mem hj) i hi
            (fun eq => ni (eq ▸ hj)) (Or.inr h))
      (fun j hj k hk ne => disjoint j (Finset.mem_insert_of_mem hj) k
        (Finset.mem_insert_of_mem hk) ne)
    have second' := restrict_fixed second (subset_union_left : E ⊆ E ∪ (C i).after)
    have first' : AmbientIsotopicFixing E
        (E ∪ (C i).before ∪ L) (E ∪ (C i).after ∪ L) := by
      simpa only [union_assoc,union_left_comm,union_comm] using! first
    have result := first'.trans second'
    simpa only [Finset.set_biUnion_insert,union_assoc] using! result

theorem finite_graph_changes_unknot_iff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (C : ι → GraphChange) (E A B : Set Space)
    (outside : ∀ i ∈ s, E ⊆ cylinderExterior (C i).box)
    (disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (C j).before ∪ (C j).after ⊆ cylinderExterior (C i).box)
    (left : A = E ∪ ⋃ i ∈ s, (C i).before)
    (right : B = E ∪ ⋃ i ∈ s, (C i).after) :
    IsUnknot A ↔ IsUnknot B := by
  have iso := (finite_graph_changes s C E outside disjoint).forget
  rw [←left,←right] at iso
  exact ⟨fun h => iso.symm.trans h, fun h => iso.trans h⟩

end
end Trefoil.RegularResolution
