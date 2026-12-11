import TrexagonCompat
import RegularCylinder

namespace Trefoil.RegularResolution
open Set
open scoped Topology
noncomputable section

structure GraphMovie where
  box : (ℝ × ℂ) ≃ₜ Space
  p : C(Time × Time,ℂ)
  q : C(Time × Time,ℂ)
  inside : ∀ v, ‖p v‖<1 ∧ ‖q v‖<1
  apart : ∀ v, p v≠q v
  ends : ∀ z : Time, z=0 ∨ z=1 → ∀ t : Time,
    p (t,z)=p (0,z) ∧ q (t,z)=q (0,z)

def GraphMovie.before (M : GraphMovie) : Set Space :=
  graphStrand M.box (fun z => M.p (0,z)) ∪ graphStrand M.box (fun z => M.q (0,z))

def GraphMovie.after (M : GraphMovie) : Set Space :=
  graphStrand M.box (fun z => M.p (1,z)) ∪ graphStrand M.box (fun z => M.q (1,z))

private theorem restrict_fixed {fixed small A B : Set Space}
    (h : AmbientIsotopicFixing fixed A B) (sub : small⊆fixed) :
    AmbientIsotopicFixing small A B := by
  obtain ⟨H,cf,ci,start,fix,last⟩ := h
  exact ⟨H,cf,ci,start,fun t x hx => fix t x (sub hx),last⟩

theorem GraphMovie.attached (M : GraphMovie) (exterior : Set Space)
    (outside : exterior⊆cylinderExterior M.box) :
    AmbientIsotopicFixing exterior (exterior∪M.before) (exterior∪M.after) := by
  obtain ⟨H,level,start,marks,rim,fixed⟩ := Tangle.extend_two_strands M.p M.q M.inside M.apart
  have move := attached_graphs_of_motion M.box
    (fun z => M.p (0,z)) (fun z => M.q (0,z))
    (fun z => M.p (1,z)) (fun z => M.q (1,z)) exterior outside
    H level start rim (fun t z w hz => fixed z (M.ends z hz) t w) (marks 1)
  apply restrict_fixed _ outside
  simpa only [GraphMovie.before,GraphMovie.after,union_assoc] using! move

theorem finite_graph_movies {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (M : ι → GraphMovie) (exterior : Set Space)
    (outside : ∀ i∈s, exterior⊆cylinderExterior (M i).box)
    (disjoint : ∀ i∈s, ∀ j∈s, i≠j →
      (M j).before∪(M j).after⊆cylinderExterior (M i).box) :
    AmbientIsotopicFixing exterior
      (exterior∪⋃i∈s,(M i).before) (exterior∪⋃i∈s,(M i).after) := by
  induction s using Finset.induction_on generalizing exterior with
  | empty => simpa using! AmbientIsotopicFixing.refl exterior exterior
  | @insert i s ni ih =>
    have hi : i∈insert i s := Finset.mem_insert_self ..
    let A := ⋃j∈s,(M j).before
    let B := ⋃j∈s,(M j).after
    have clear : exterior∪A⊆cylinderExterior (M i).box := by
      intro x hx
      rcases hx with h|h
      · exact outside i hi h
      · obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp h
        exact disjoint i hi j (Finset.mem_insert_of_mem hj)
          (fun eq => ni (eq ▸ hj)) (Or.inl xj)
    have first := restrict_fixed ((M i).attached (exterior∪A) clear)
      (subset_union_left : exterior⊆exterior∪A)
    have second := ih (exterior∪(M i).after)
      (fun j hj x hx => by
        rcases hx with h|h
        · exact outside j (Finset.mem_insert_of_mem hj) h
        · exact disjoint j (Finset.mem_insert_of_mem hj) i hi
            (fun eq => ni (eq ▸ hj)) (Or.inr h))
      (fun j hj k hk ne => disjoint j (Finset.mem_insert_of_mem hj) k
        (Finset.mem_insert_of_mem hk) ne)
    have second' := restrict_fixed second
      (subset_union_left : exterior⊆exterior∪(M i).after)
    have first' : AmbientIsotopicFixing exterior
        (exterior∪(M i).before∪A) (exterior∪(M i).after∪A) := by
      simpa only [union_assoc,union_left_comm,union_comm] using! first
    simpa only [Finset.set_biUnion_insert,union_assoc] using! first'.trans second'

structure FiniteGraphMovies (A B : Set Space) where
  count : ℕ
  movie : Fin count → GraphMovie
  exterior : Set Space
  outside : ∀ i, exterior⊆cylinderExterior (movie i).box
  disjoint : ∀ i j, i≠j →
    (movie j).before∪(movie j).after⊆cylinderExterior (movie i).box
  left : A=exterior∪⋃i,(movie i).before
  right : B=exterior∪⋃i,(movie i).after

theorem FiniteGraphMovies.ambient {A B : Set Space} (D : FiniteGraphMovies A B) :
    AmbientIsotopicFixing D.exterior A B := by
  have move := finite_graph_movies Finset.univ D.movie D.exterior
    (fun i _ => D.outside i) (fun i _ j _ ne => D.disjoint i j ne)
  simpa only [Finset.mem_univ,iUnion_true,←D.left,←D.right] using! move

theorem FiniteGraphMovies.unknot_iff {A B : Set Space} (D : FiniteGraphMovies A B) :
    IsUnknot A ↔ IsUnknot B :=
  ⟨fun h => D.ambient.forget.symm.trans h,fun h => D.ambient.forget.trans h⟩

end
end Trefoil.RegularResolution
