import PolygonCornerChart
import KnotRemanence.DeletionCutVisits
namespace KnotRemanence.PolygonRounding
open Set Filter Topology Classical
open scoped ContDiff
noncomputable section

/-- Compose motions in pairwise disjoint regions. On each region the composite
agrees pointwise with the designated motion, at every time. -/
theorem combine_disjoint {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (O : ι → Set X) (sep : ∀ i k, i ≠ k → Disjoint (O i) (O k))
    (A : ι → AmbientIsotopy X)
    (fix : ∀ i t p, p ∉ O i → (A i).homeomorph t p = p) :
    ∃ H : AmbientIsotopy X,
      (∀ i t p, p ∈ O i → H.homeomorph t p = (A i).homeomorph t p) ∧
      ∀ t p, (∀ i, p ∉ O i) → H.homeomorph t p = p := by
  classical
  let _ := Fintype.ofFinite ι
  have each (s : Finset ι) : ∃ H : AmbientIsotopy X,
      (∀ i ∈ s, ∀ t p, p ∈ O i → H.homeomorph t p = (A i).homeomorph t p) ∧
      ∀ t p, (∀ i ∈ s, p ∉ O i) → H.homeomorph t p = p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.refl _,by simp,fun _ _ _ => rfl⟩
    | @insert k s hk ih =>
      obtain ⟨B,on,out⟩ := ih
      refine ⟨B.trans (A k),?_,?_⟩
      · intro i hi t p hp
        change (A k).homeomorph t (B.homeomorph t p) = _
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rw [out t p (fun i hi hiO => (Set.disjoint_left.mp (sep i _ (ne_of_mem_of_not_mem hi hk))) hiO hp)]
        · rw [on i hi t p hp]
          apply fix
          have stable : (A i).homeomorph t p ∈ O i := by
            by_contra hn
            exact hn (((A i).homeomorph t).injective (fix i t _ hn).symm ▸ hp)
          exact Set.disjoint_left.mp (sep _ _ (ne_of_mem_of_not_mem hi hk)) stable
      · intro t p h
        change (A k).homeomorph t (B.homeomorph t p) = p
        rw [out t p (fun i hi => h i (Finset.mem_insert_of_mem hi)),fix k t p (h k (Finset.mem_insert_self ..))]
  simpa using each Finset.univ

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable (P : CyclicPolygon I Point3) (N : Point3) (j : Fin 3)

def vertex (i : I) : Plane := pullProjection (axialLongLinear N j (P.point i))
def edge (i : I) (s : ℝ) : Plane :=
  vertex P N j i + s • (vertex P N j (P.next i) - vertex P N j i)

theorem edge_project (i : I) (s : ℝ) :
    edge P N j i s = pullProjection (axialLongLinear N j (edgePoint (P.point i) (P.point (P.next i)) s)) := by
  unfold edgePoint
  simp only [map_add,map_smul,map_sub]
  rfl

theorem corner_det (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) (i : I) :
    pullPlaneDet (vertex P N j (P.next i)-vertex P N j i)
      (vertex P N j (P.next (P.next i))-vertex P N j (P.next i)) ≠ 0 := by
  let v := P.next i
  let w := P.next (P.next i)
  have hr := g.triangles ![i,v,w] (three_indices_injective _ _ _ (P.next_ne i).symm
    (P.next_next_ne i).symm (P.next_ne (P.next i)).symm)
  change scalarTriple (P.point v-P.point i) (P.point w-P.point i) N ≠ 0 at hr
  have h := axialLongLinear_plane_det hj (P.point v-P.point i) (P.point w-P.point v)
  simp only [map_sub] at h
  rw [show pullPlaneDet (vertex P N j (P.next i)-vertex P N j i)
      (vertex P N j (P.next (P.next i))-vertex P N j (P.next i)) =
      scalarTriple (P.point v-P.point i) (P.point w-P.point v) N from h]
  convert hr using 1
  simp only [scalarTriple,Pi.sub_apply]
  ring

/-- A projected vertex can only be reached at the endpoints of the two incident edges. -/
theorem vertex_eq_edge_iff (g : P.RegularAxialProjection N j) (hj : N j ≠ 0)
    (v i : I) (s : ℝ) :
    vertex P N j v = edge P N j i s ↔ (v=i ∧ s=0) ∨ (v=P.next i ∧ s=1) := by
  rw [edge_project]
  change pullProjection (axialLongLinear N j _) = _ ↔ _
  rw [axialLongLinear_same_fibers hj]
  constructor
  · intro h
    by_cases hv : v=i
    · subst v
      exact Or.inl ⟨rfl, (P.projected_edge_injective j g i (by simpa only [edgePoint_zero] using h : axialProject N j (edgePoint (P.point i) (P.point (P.next i)) 0) = _)).symm⟩
    by_cases hv' : v=P.next i
    · subst v
      exact Or.inr ⟨rfl, (P.projected_edge_injective j g i (by simpa only [edgePoint_one] using h : axialProject N j (edgePoint (P.point i) (P.point (P.next i)) 1) = _)).symm⟩
    exact (g.vertex_off_other_line (P.next_ne i).symm (Ne.symm hv) (Ne.symm hv') s h).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp only [edgePoint_one,edgePoint_zero]

/-- Exclude the half of every edge incident with a different vertex and a
closed protected set, for example small neighborhoods of crossings and the cut. -/
def foreign (v : I) : Set Plane :=
  (⋃ i : I, if i = v then ∅ else edge P N j i '' Icc 0 (1/2)) ∪
  (⋃ i : I, if P.next i = v then ∅ else edge P N j i '' Icc (1/2) 1)

theorem foreign_closed (v : I) : IsClosed (foreign P N j v) := by
  classical
  have con (i : I) : Continuous (edge P N j i) := by unfold edge; fun_prop
  apply IsClosed.union <;> apply isClosed_iUnion_of_finite <;> intro i <;> split
  all_goals first | exact isClosed_empty | exact (isCompact_Icc.image (con i)).isClosed

theorem vertex_not_foreign (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) (v : I) :
    vertex P N j v ∉ foreign P N j v := by
  classical
  unfold foreign
  rintro (h | h) <;> obtain ⟨i,hi⟩ := mem_iUnion.mp h <;> split at hi
  all_goals try exact hi.elim
  all_goals
    obtain ⟨s,hs,he⟩ := hi
    rcases (vertex_eq_edge_iff P N j g hj v i s).mp he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals first | contradiction | norm_num at hs

def cell (v : I) : Set Plane :=
  {p | ∀ i, i ≠ v → dist p (vertex P N j v) < dist p (vertex P N j i)}

theorem cell_open (v : I) : IsOpen (cell P N j v) := by
  classical
  have e : cell P N j v = ⋂ i : {i : I // i ≠ v},
      {p | dist p (vertex P N j v) < dist p (vertex P N j i)} := by
    ext p
    simp [cell]
  rw [e]
  exact isOpen_iInter_of_finite (fun _ => isOpen_lt (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const))

theorem vertex_mem_cell (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) (v : I) :
    vertex P N j v ∈ cell P N j v := by
  intro i hi
  rw [dist_self,dist_pos]
  intro he
  have hh : vertex P N j v = edge P N j i 0 := by simpa [edge] using he
  rcases (vertex_eq_edge_iff P N j g hj v i 0).mp hh with h | h
  · exact hi h.1.symm
  · norm_num at h

def incoming (v : I) := vertex P N j v - vertex P N j (P.next.symm v)
def outgoing (v : I) := vertex P N j (P.next v) - vertex P N j v
def bend (v : I) := broken (vertex P N j v) (incoming P N j v) (outgoing P N j v)

theorem bend_start (i : I) {t : ℝ} (ht : 0 ≤ t) :
    bend P N j i t = edge P N j i t := by
  rcases eq_or_lt_of_le ht with rfl | h
  · simp [bend,broken,edge]
  · simp [bend,broken,not_le.mpr h,edge,outgoing]

theorem bend_end (i : I) {t : ℝ} (ht : t ≤ 1) :
    bend P N j (P.next i) (t-1) = edge P N j i t := by
  simp [bend,broken,sub_nonpos.mpr ht,incoming,edge,sub_smul]
  module

/-- One global planar isotopy rounds all vertices. Its endpoint is a smooth
regular arc across each vertex, on the two adjacent half-edges with their original
edge clocks. Every motion is the identity on an open neighborhood of K. -/
structure Rounding (K : Set Plane) where
  motion : AmbientIsotopy Plane
  arc : I → ℝ → Plane
  smooth : ∀ i, ContDiff ℝ ∞ (arc i)
  regular : ∀ i t, deriv (arc i) t ≠ 0
  firstHalf : ∀ i t, t ∈ Icc 0 (1/2) → motion.homeomorph 1 (edge P N j i t) = arc i t
  secondHalf : ∀ i t, t ∈ Icc (1/2) 1 → motion.homeomorph 1 (edge P N j i t) = arc (P.next i) (t-1)
  unchanged : ∀ i t, 1/4 ≤ |t| → arc i t = bend P N j i t
  stages : ∃ A : I → AmbientIsotopy Plane,
    (∀ i t, t ∈ Icc 0 (1/2) → ∀ k, (A k).homeomorph 1 (edge P N j i t) =
      if k = i then motion.homeomorph 1 (edge P N j i t) else edge P N j i t) ∧
    (∀ i t, t ∈ Icc (1/2) 1 → ∀ k, (A k).homeomorph 1 (edge P N j i t) =
      if k = P.next i then motion.homeomorph 1 (edge P N j i t) else edge P N j i t) ∧
    ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ ∀ s k p, p ∈ V → (A k).homeomorph s p = p
  fixedNear : ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ ∀ s p, p ∈ V → motion.homeomorph s p = p

theorem round_polygon (g : P.RegularAxialProjection N j) (hj : N j ≠ 0)
    (K : Set Plane) (hK : IsClosed K) (avoids : ∀ i, vertex P N j i ∉ K) :
    Nonempty (Rounding P N j K) := by
  classical
  obtain ⟨U,V,openU,openV,verts,Ksub,UV⟩ :=
    normal_separation (Set.finite_range (vertex P N j)).isClosed hK
      (Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩; exact avoids i))
  let O (i : I) := U ∩ cell P N j i ∩ (foreign P N j i)ᶜ
  have mem (i : I) : O i ∈ 𝓝 (vertex P N j i) :=
    ((openU.inter (cell_open P N j i)).inter (foreign_closed P N j i).isOpen_compl).mem_nhds
      ⟨⟨verts (mem_range_self i),vertex_mem_cell P N j g hj i⟩,vertex_not_foreign P N j g hj i⟩
  have sep (i k : I) (h : i ≠ k) : Disjoint (O i) (O k) := by
    apply Set.disjoint_left.mpr
    intro p hi hk
    exact lt_asymm (hi.1.2 k h.symm) (hk.1.2 i h)
  have det (i : I) : pullPlaneDet (incoming P N j i) (outgoing P N j i) ≠ 0 := by
    simpa [incoming,outgoing] using corner_det P N j g hj (P.next.symm i)
  choose A f sm _ rg on outside fixed using fun i => round_in_neighborhood
    (vertex P N j i) (incoming P N j i) (outgoing P N j i) (det i) (O i) (mem i) (1/4) (by norm_num)
  obtain ⟨H,inside,off⟩ := combine_disjoint O sep A fixed
  have action (i : I) (p : Plane) (others : ∀ k, k ≠ i → p ∈ foreign P N j k) :
      H.homeomorph 1 p = (A i).homeomorph 1 p := by
    by_cases hi : p ∈ O i
    · exact inside i 1 p hi
    rw [fixed i 1 p hi]
    apply off
    intro k hk
    by_cases e : k = i
    · exact hi (e ▸ hk)
    · exact hk.2 (others k e)
  have first (i : I) (t : ℝ) (ht : t ∈ Icc 0 (1/2)) (k : I) (hk : k ≠ i) :
      edge P N j i t ∈ foreign P N j k :=
    Or.inl (mem_iUnion.mpr ⟨i,by simpa only [ite_eq_right (Ne.symm hk)] using mem_image_of_mem (edge P N j i) ht⟩)
  have last (i : I) (t : ℝ) (ht : t ∈ Icc (1/2) 1) (k : I) (hk : k ≠ P.next i) :
      edge P N j i t ∈ foreign P N j k :=
    Or.inr (mem_iUnion.mpr ⟨i,by simpa only [ite_eq_right (Ne.symm hk)] using mem_image_of_mem (edge P N j i) ht⟩)
  have piece (i : I) (p : Plane) (oth : ∀ k, k ≠ i → p ∈ foreign P N j k) (k : I) :
      (A k).homeomorph 1 p = if k = i then H.homeomorph 1 p else p := by
    split
    · subst k; exact (action i p oth).symm
    · rename_i hk; exact fixed k 1 p (fun m => m.2 (oth k hk))
  refine ⟨⟨H,f,sm,rg,?_,?_,outside,⟨A,fun i t ht => piece i _ (first i t ht),
    fun i t ht => piece _ _ (last i t ht),V,openV,Ksub,
    fun s k p hp => fixed k s p (fun m => Set.disjoint_left.mp UV m.1.1 hp)⟩,V,openV,Ksub,?_⟩⟩
  · intro i t ht
    rw [action i _ (first i t ht),← bend_start P N j i ht.1]
    exact on i t
  · intro i t ht
    rw [action (P.next i) _ (last i t ht),← bend_end P N j i ht.2]
    exact on (P.next i) (t-1)
  · intro s p hp
    exact off s p (fun i h => Set.disjoint_left.mp UV h.1.1 hp)

end
end KnotRemanence.PolygonRounding
