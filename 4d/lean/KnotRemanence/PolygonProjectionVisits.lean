module

public import KnotRemanence.PolygonPeriodic
public import KnotRemanence.GaussAxisPairGeometry
public import KnotRemanence.PolygonCrossing

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {I J : Type*}

theorem GaussAxis.restrict {p : I → Point3} {N : Point3} (g : GaussAxis p N)
    (f : J → I) (hf : Function.Injective f) : GaussAxis (p ∘ f) N where
  nonzero := g.nonzero
  triangles q hq := g.triangles (f ∘ q) (hf.comp hq)
  directions q hq := g.directions (f ∘ q) hq
  triples q hq hv := g.triples (f ∘ q) (hf.comp hq) hv

theorem lineMap_eq_edgePoint (A B : Point3) (s : ℝ) :
    AffineMap.lineMap A B s = edgePoint A B s := by
  simp only [AffineMap.lineMap_apply_module,edgePoint]
  module

variable [Fintype I] [TopologicalSpace I] [DiscreteTopology I]

/-- The projection assumptions used by the geometric cut: no three
projected vertices are collinear, and every proper crossing is transverse. -/
structure CyclicPolygon.RegularAxialProjection (P : CyclicPolygon I Point3)
    (N : Point3) (j : Fin 3) : Prop where
  triangles : ∀ q : Fin 3 → I, Function.Injective q → triangleAxis P.point q N ≠ 0
  crossings : ∀ i k, P.Nonadjacent i k → ∀ s t : ℝ,
    s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 →
    axialProject N j (edgePoint (P.point i) (P.point (P.next i)) s) =
      axialProject N j (edgePoint (P.point k) (P.point (P.next k)) t) →
    AxialCross.determinant N (P.point i) (P.point (P.next i))
      (P.point k) (P.point (P.next k)) ≠ 0

theorem CyclicPolygon.regularProjection_of_gaussAxis (P : CyclicPolygon I Point3)
    (hinj : Function.Injective P.point) {N : Point3} (g : GaussAxis P.point N)
    (j : Fin 3) (hj : N j ≠ 0) : P.RegularAxialProjection N j := by
  refine ⟨g.triangles,?_⟩
  intro i k hik s t hs ht he
  obtain hd | ⟨hd,_⟩ := g.pair_regular hinj j hj (P.nonadjacent_indices_injective hik)
  · exact (hd s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) he).elim
  · exact hd

theorem CyclicPolygon.RegularAxialProjection.vertex_off_other_line
    {P : CyclicPolygon I Point3} {N : Point3} {j : Fin 3} (g : P.RegularAxialProjection N j)
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : ℝ) :
    axialProject N j (P.point c) ≠ axialProject N j (edgePoint (P.point a) (P.point b) s) := by
  intro h
  have htr := g.triangles ![a,b,c] (three_indices_injective a b c hab hac hbc)
  change scalarTriple (P.point b-P.point a) (P.point c-P.point a) N ≠ 0 at htr
  rw [axialProject_edgePoint] at h
  have he : axialProject N j (P.point c)-axialProject N j (P.point a) =
      s • (axialProject N j (P.point b)-axialProject N j (P.point a)) := by
    unfold edgePoint at h
    linear_combination (norm := abel) h
  exact triangleAxis_ne_zero_of_smul_contra _ _ _ _
    (by rwa [triangleAxis_project]) _ he

theorem CyclicPolygon.projected_edge_injective (P : CyclicPolygon I Point3)
    {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j) (i : I) :
    Function.Injective (fun s => axialProject N j (edgePoint (P.point i) (P.point (P.next i)) s)) := by
  have hne : axialProject N j (P.point (P.next i)) ≠ axialProject N j (P.point i) := by
    simpa only [edgePoint_zero] using g.vertex_off_other_line
      (P.next_next_ne i).symm (P.next_ne i).symm (P.next.injective.ne (P.next_ne i)) 0
  intro s t he
  dsimp only at he
  rw [axialProject_edgePoint,axialProject_edgePoint] at he
  simp only [← lineMap_eq_edgePoint] at he
  exact AffineMap.lineMap_injective ℝ hne.symm he

theorem CyclicPolygon.projected_adjacent_parameters (P : CyclicPolygon I Point3)
    {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j) (hj : N j ≠ 0)
    (i : I) {s t : ℝ}
    (he : axialProject N j (edgePoint (P.point i) (P.point (P.next i)) s) =
      axialProject N j (edgePoint (P.point (P.next i)) (P.point (P.next (P.next i))) t)) :
    s = 1 ∧ t = 0 := by
  have htr := g.triangles ![i,P.next i,P.next (P.next i)]
    (three_indices_injective _ _ _ (P.next_ne i).symm
      (P.next_next_ne i).symm (P.next_ne (P.next i)).symm)
  have hd : AxialCross.determinant N (P.point i) (P.point (P.next i))
      (P.point (P.next i)) (P.point (P.next (P.next i))) ≠ 0 := by
    convert htr using 1
    change scalarTriple (P.point (P.next i)-P.point i)
      (P.point (P.next (P.next i))-P.point (P.next i)) N =
      scalarTriple (P.point (P.next i)-P.point i) (P.point (P.next (P.next i))-P.point i) N
    simp only [scalarTriple,Pi.sub_apply]
    ring
  have h := AxialCross.projected_intersection_iff N (P.point i) (P.point (P.next i))
    (P.point (P.next i)) (P.point (P.next (P.next i))) j hj hd
  have hc := (h 1 0).mp (by simp only [edgePoint_one,edgePoint_zero])
  have hs := (h s t).mp he
  exact ⟨hs.1.trans hc.1.symm,hs.2.trans hc.2.symm⟩

/-- Every repeated projected visit comes from a proper nonadjacent
crossing. The half-open parametrization excludes duplicated vertex visits. -/
theorem CyclicPolygon.periodic_projected_collision_pair (P : CyclicPolygon I Point3)
    (a : I) {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) {s t : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hne : s ≠ t)
    (he : axialProject N j (P.periodicParam a s) = axialProject N j (P.periodicParam a t)) :
    ∃ (i k : I) (u v : ℝ), P.Nonadjacent i k ∧ u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 ∧
      s = P.edgeTime a i u ∧ t = P.edgeTime a k v ∧
      axialProject N j (edgePoint (P.point i) (P.point (P.next i)) u) =
        axialProject N j (edgePoint (P.point k) (P.point (P.next k)) v) := by
  obtain ⟨i,u,hu,rfl⟩ := P.exists_edgeTime a hs
  obtain ⟨k,v,hv,rfl⟩ := P.exists_edgeTime a ht
  simp only [P.periodicParam_edge,lineMap_eq_edgePoint] at he
  have hik : i ≠ k := by
    intro h
    subst k
    have huv := P.projected_edge_injective j g i he
    exact hne (congrArg (P.edgeTime a i) huv)
  have hnik : P.next i ≠ k := by
    intro h
    subst k
    exact (ne_of_lt hu) (P.projected_adjacent_parameters j g hj i he).1
  have hnki : P.next k ≠ i := by
    intro h
    subst i
    exact (ne_of_lt hv) (P.projected_adjacent_parameters j g hj k he.symm).1
  have hnon : P.Nonadjacent i k := ⟨hik,hnik,hnki⟩
  have hu' : (u : ℝ) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne u.property.1 ?_,hu⟩
    intro h
    have hz : (u : ℝ) = 0 := h.symm
    rw [hz,edgePoint_zero] at he
    exact g.vertex_off_other_line (P.next_ne k).symm hik.symm hnki _ he
  have hv' : (v : ℝ) ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne v.property.1 ?_,hv⟩
    intro h
    have hz : (v : ℝ) = 0 := h.symm
    rw [hz,edgePoint_zero] at he
    exact g.vertex_off_other_line (P.next_ne i).symm hik hnik _ he.symm
  exact ⟨i,k,u,v,hnon,hu',hv',rfl,rfl,he⟩

theorem CyclicPolygon.periodic_projected_collision (P : CyclicPolygon I Point3)
    (a : I) {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) {s t : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hne : s ≠ t)
    (he : axialProject N j (P.periodicParam a s) = axialProject N j (P.periodicParam a t)) :
    ∃ i k, P.Nonadjacent i k ∧
      AxialCross.first N (P.point i) (P.point (P.next i))
        (P.point k) (P.point (P.next k)) ∈ Ioo (0:ℝ) 1 ∧
      s = P.edgeTime a i (AxialCross.first N (P.point i) (P.point (P.next i))
        (P.point k) (P.point (P.next k))) := by
  obtain ⟨i,k,u,v,hnon,hu,hv,h₁,_,hp⟩ :=
    P.periodic_projected_collision_pair a j g hj hs ht hne he
  have hd := g.crossings i k hnon u v hu hv hp
  have hh := (AxialCross.projected_intersection_iff N _ _ _ _ j hj hd u v).mp hp
  exact ⟨i,k,hnon,hh.1 ▸ hu,h₁.trans (congrArg (P.edgeTime a i) hh.1)⟩

def CyclicPolygon.projectedVisitSet (P : CyclicPolygon I Point3) (a : I) (N : Point3) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (I × I)).filter (fun b : I × I => P.Nonadjacent b.1 b.2 ∧
    AxialCross.first N (P.point b.1) (P.point (P.next b.1))
      (P.point b.2) (P.point (P.next b.2)) ∈ Ioo (0:ℝ) 1)).image
    (fun b => P.edgeTime a b.1 (AxialCross.first N (P.point b.1) (P.point (P.next b.1))
      (P.point b.2) (P.point (P.next b.2))))

theorem CyclicPolygon.projectedVisitSet_interior (P : CyclicPolygon I Point3) (a : I)
    (N : Point3) : ∀ t ∈ P.projectedVisitSet a N, t ∈ Ioo (0:ℝ) 1 := by
  classical
  intro t ht
  change t ∈ Finset.image _ _ at ht
  obtain ⟨⟨i,k⟩,h,rfl⟩ := Finset.mem_image.mp ht
  exact P.edgeTime_mem_Ioo a i (Finset.mem_filter.mp h).2.2

theorem CyclicPolygon.projectedVisitSet_complete (P : CyclicPolygon I Point3) (a : I)
    {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) {s t : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hne : s ≠ t)
    (he : axialProject N j (P.periodicParam a s) = axialProject N j (P.periodicParam a t)) :
    s ∈ P.projectedVisitSet a N := by
  classical
  obtain ⟨i,k,hik,hint,rfl⟩ := P.periodic_projected_collision a j g hj hs ht hne he
  change _ ∈ Finset.image _ _
  exact Finset.mem_image.mpr ⟨(i,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik,hint⟩,rfl⟩

end
end KnotRemanence
