module

public import KnotRemanence.PolygonGaussEvent

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

variable {n r : ℕ}

/-- Once the deletion state is fixed, every nonincident polygon edge pair
has an underlying candidate crossing label with its two branch names. -/
theorem CyclicPolygon.delete_requires_gaussLabel
    (P : CyclicPolygon (Fin n) Point3) (D : IndependentDeletion (Fin n) r)
    (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card (Fin n))
    (x : Cube r) {i j : D.Retained x} (hij : (P.delete D hnext hn x).Nonadjacent i j) :
    ∃ a : DeletionGaussLabel D, D.gaussPool.active a x = true ∧
      ((D.edgeStart a.val.1 = i.val ∧ D.edgeStart a.val.2 = j.val) ∨
       (D.edgeStart a.val.1 = j.val ∧ D.edgeStart a.val.2 = i.val)) := by
  let Q := P.delete D hnext hn x
  have hi := D.successor_has_active_edge x i.val i.property
  have hj := D.successor_has_active_edge x j.val j.property
  obtain ⟨e,he,hes,hef⟩ := hi
  obtain ⟨f,hf,hfs,hff⟩ := hj
  have hne : D.candidateRank e ≠ D.candidateRank f := by
    intro hh
    have hsame := D.candidateRank_injective hh
    have h := hes.symm.trans ((congrArg D.edgeStart hsame).trans hfs)
    exact hij.1 (Subtype.ext h)
  have make (e f : DeletionEdge (Fin n) r) (i j : D.Retained x)
      (he : D.edgeActive e x = true) (hf : D.edgeActive f x = true)
      (hes : D.edgeStart e = i.val) (hfs : D.edgeStart f = j.val)
      (hef : D.edgeEnd e = (Q.next i).val) (hff : D.edgeEnd f = (Q.next j).val)
      (hord : D.candidateRank e < D.candidateRank f) (hnon : Q.Nonadjacent i j) :
      ∃ a : DeletionGaussLabel D, D.gaussPool.active a x = true ∧
        D.edgeStart a.val.1 = i.val ∧ D.edgeStart a.val.2 = j.val := by
    let a : DeletionGaussLabel D := ⟨(e,f),hord,by
      change Function.Injective (![D.edgeStart e,D.edgeEnd e,D.edgeStart f,D.edgeEnd f] : Fin 4 → Fin n)
      rw [hes,hef,hfs,hff]
      have heq : (![i.val,(Q.next i).val,j.val,(Q.next j).val] : Fin 4 → Fin n) =
          Subtype.val ∘ ![i,Q.next i,j,Q.next j] := by
        funext k
        fin_cases k <;> rfl
      rw [heq]
      exact Subtype.val_injective.comp (Q.nonadjacent_indices_injective hnon),x,he,hf⟩
    exact ⟨a,(D.gaussPool_active a x).mpr ⟨he,hf⟩,hes,hfs⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨a,ha,hi,hj⟩ := make e f i j he hf hes hfs hef hff h hij
    exact ⟨a,ha,Or.inl ⟨hi,hj⟩⟩
  · obtain ⟨a,ha,hj,hi⟩ := make f e j i hf he hfs hes hff hef h
      ⟨hij.1.symm,hij.2.2,hij.2.1⟩
    exact ⟨a,ha,Or.inr ⟨hj,hi⟩⟩

/-- Two open edges meet in the specified projection. -/
def CyclicPolygon.ProjectedInteriorsMeet {I : Type*} [Fintype I] (Q : CyclicPolygon I Point3)
    (π : Point3 → Point3) (i j : I) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
    π (edgePoint (Q.point i) (Q.point (Q.next i)) s) =
      π (edgePoint (Q.point j) (Q.point (Q.next j)) t)

theorem CyclicPolygon.projectedInteriorsMeet_comm {I : Type*} [Fintype I]
    (Q : CyclicPolygon I Point3) (π : Point3 → Point3) (i j : I) :
    Q.ProjectedInteriorsMeet π i j ↔ Q.ProjectedInteriorsMeet π j i := by
  constructor <;> rintro ⟨s,hs,t,ht,h⟩ <;> exact ⟨t,ht,s,hs,h.symm⟩

/-- The present labels are exactly the proper nonadjacent crossings of
the retained polygon in the fixed projection. This uses the actual
geometric successor edges rather than a separate diagram for each state. -/
theorem CyclicPolygon.delete_gauss_exact (P : CyclicPolygon (Fin n) Point3)
    (D : IndependentDeletion (Fin n) r) (hnext : D.next = P.next)
    (hn : 5 ≤ Fintype.card (Fin n)) (x : Cube r)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (k : Fin 3) (hk : N k ≠ 0) (t : ℝ) (B : DiagramData (DeletionGaussLabel D))
    (hrep : (D.gaussMotion p hp N k hk).Represents D.gaussPool t x B)
    {i j : D.Retained x} (hij : (P.delete D hnext hn x).Nonadjacent i j) :
    ((P.withPoints (p t)).delete D hnext hn x).ProjectedInteriorsMeet (axialProject N k) i j ↔
      ∃ a, B.present a = true ∧
        ((D.edgeStart a.val.1 = i.val ∧ D.edgeStart a.val.2 = j.val) ∨
         (D.edgeStart a.val.1 = j.val ∧ D.edgeStart a.val.2 = i.val)) := by
  let S := D.gaussMotion p hp N k hk
  let Q := (P.withPoints (p t)).delete D hnext hn x
  let π := axialProject N k
  have hh (a : DeletionGaussLabel D) (i j : D.Retained x)
      (ha : D.gaussPool.active a x = true)
      (hs : D.edgeStart a.val.1 = i.val) (ht : D.edgeStart a.val.2 = j.val) :
      S.GeometricCrossing a t ↔ Q.ProjectedInteriorsMeet π i j := by
    obtain ⟨hL,hR⟩ := (D.gaussPool_active a x).mp ha
    have hL' := (D.active_edge_is_successor x a.val.1 hL).2
    have hR' := (D.active_edge_is_successor x a.val.2 hR).2
    rw [hs] at hL'
    rw [ht] at hR'
    change (Q.next i).val = D.edgeEnd a.val.1 at hL'
    change (Q.next j).val = D.edgeEnd a.val.2 at hR'
    change (∃ s ∈ Ioo (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) 1,
        π (edgePoint (p t (D.edgeStart a.val.1)) (p t (D.edgeEnd a.val.1)) s) =
          π (edgePoint (p t (D.edgeStart a.val.2)) (p t (D.edgeEnd a.val.2)) w)) ↔
      (∃ s ∈ Ioo (0 : ℝ) 1, ∃ w ∈ Ioo (0 : ℝ) 1,
        π (edgePoint (p t i.val) (p t (Q.next i).val) s) =
          π (edgePoint (p t j.val) (p t (Q.next j).val) w))
    rw [hs,ht,hL',hR']
  constructor
  · intro h
    obtain ⟨a,ha,hor⟩ := P.delete_requires_gaussLabel D hnext hn x hij
    refine ⟨a,(hrep.1 a).mpr ⟨?_,ha⟩,hor⟩
    rcases hor with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact (hh a i j ha hl hr).mpr h
    · exact (hh a j i ha hl hr).mpr ((Q.projectedInteriorsMeet_comm π i j).mp h)
  · rintro ⟨a,ha,hor⟩
    have ⟨h,ha'⟩ := (hrep.1 a).mp ha
    rcases hor with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact (hh a i j ha' hl hr).mp h
    · exact (Q.projectedInteriorsMeet_comm π i j).mpr ((hh a j i ha' hl hr).mp h)

/-- Geometric chains are measured in the original traversal time, with
a shortcut covering two edge intervals rather than one. -/
def IndependentDeletion.edgeTraversalValue (D : IndependentDeletion (Fin n) r)
    (e : DeletionEdge (Fin n) r) (s : ℝ) : ℝ :=
  (D.edgeStart e).val + (deletionEdgeStep e : ℝ)*s

theorem IndependentDeletion.active_edgeTraversal_in_cut
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hnext : D.next = finRotate n)
    (x : Cube r) (i₀ : Fin n) (h₀ : i₀.val = 0) (hretain : D.removed x i₀ = false)
    {e : DeletionEdge (Fin n) r} (he : D.edgeActive e x = true) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    D.edgeTraversalValue e s ∈ Ioo 0 (n : ℝ) := by
  have hstep : 0 < (deletionEdgeStep e : ℝ) := by
    exact_mod_cast (show 0 < deletionEdgeStep e by have := deletionEdgeStep_bounds e; omega)
  have hbound : (D.edgeStart e).val + (deletionEdgeStep e : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast D.active_edge_before_cut hn hnext x i₀ h₀ hretain e he
  unfold IndependentDeletion.edgeTraversalValue
  refine ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos hstep hs.1),?_⟩
  have hh := mul_lt_mul_of_pos_left hs.2 hstep
  rw [mul_one] at hh
  linarith

/-- The rank comparison used by the common template equals the true
linearized traversal comparison at two active interior endpoints. -/
theorem IndependentDeletion.gaussBefore_iff_traversal_lt
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hnext : D.next = finRotate n)
    (x : Cube r) (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (a b : DeletionGaussLabel D × Bool)
    (ha : D.gaussPool.active a.1 x = true) (hb : D.gaussPool.active b.1 x = true)
    (hpa : (D.gaussMotion p hp N j hj).position a t ∈ Ioo 0 1)
    (hpb : (D.gaussMotion p hp N j hj).position b t ∈ Ioo 0 1) :
    let S := D.gaussMotion p hp N j hj
    S.Before a b t ↔ D.edgeTraversalValue (S.edge a) (S.position a t) <
      D.edgeTraversalValue (S.edge b) (S.position b t) := by
  let S := D.gaussMotion p hp N j hj
  let e := S.edge a
  let f := S.edge b
  let s := S.position a t
  let u := S.position b t
  have active (a : DeletionGaussLabel D × Bool) (ha : D.gaussPool.active a.1 x = true) :
      D.edgeActive (S.edge a) x = true := by
    obtain ⟨k,b⟩ := a
    obtain ⟨hl,hr⟩ := (D.gaussPool_active k x).mp ha
    cases b
    · exact hl
    · exact hr
  have he : D.edgeActive e x = true := active a ha
  have hf : D.edgeActive f x = true := active b hb
  have sep (e f : DeletionEdge (Fin n) r) (s u : ℝ)
      (he : D.edgeActive e x = true) (hf : D.edgeActive f x = true)
      (hs : s ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
      (hlt : (D.edgeStart e).val < (D.edgeStart f).val) :
      D.edgeTraversalValue e s < D.edgeTraversalValue f u := by
    have hsep : (D.edgeStart e).val + (deletionEdgeStep e : ℝ) ≤ (D.edgeStart f).val := by
      exact_mod_cast D.active_edge_intervals_ordered hn hnext x he hf hlt
    have hste : 0 < (deletionEdgeStep e : ℝ) := by
      exact_mod_cast (show 0 < deletionEdgeStep e by have := deletionEdgeStep_bounds e; omega)
    have hstf : 0 < (deletionEdgeStep f : ℝ) := by
      exact_mod_cast (show 0 < deletionEdgeStep f by have := deletionEdgeStep_bounds f; omega)
    have hu' := mul_pos hstf hu.1
    have hs' := mul_lt_mul_of_pos_left hs.2 hste
    rw [mul_one] at hs'
    unfold IndependentDeletion.edgeTraversalValue
    linarith
  have hmain : D.candidateRank e < D.candidateRank f ∨ (e = f ∧ s < u) ↔
      D.edgeTraversalValue e s < D.edgeTraversalValue f u := by
    have hste : 0 < (deletionEdgeStep e : ℝ) := by
      exact_mod_cast (show 0 < deletionEdgeStep e by have := deletionEdgeStep_bounds e; omega)
    by_cases hEF : e = f
    · rw [← hEF]
      simp only [lt_irrefl,false_or,true_and,IndependentDeletion.edgeTraversalValue,
        add_lt_add_iff_left,mul_lt_mul_iff_of_pos_left hste]
    · have hn' : (D.edgeStart e).val ≠ (D.edgeStart f).val :=
        fun h => hEF (D.active_edge_start_injective hn hnext x he hf (Fin.ext h))
      rcases lt_or_gt_of_ne hn' with hlt | hgt
      · exact iff_of_true (Or.inl (D.candidateRank_lt_of_start_lt hlt))
          (sep e f s u he hf hpa hpb hlt)
      · exact iff_of_false (fun h => h.elim (not_lt_of_gt (D.candidateRank_lt_of_start_lt hgt))
          (fun h => hEF h.1)) (not_lt_of_gt (sep f e u s hf he hpb hpa hgt))
  exact hmain

end
end KnotRemanence
