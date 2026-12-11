module

public import KnotRemanence.DeletionCutOrder
public import KnotRemanence.CutCollisionExhaustion

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {n r : ℕ}

theorem IndependentDeletion.retainedEdgeStart_point
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : Fin n → Point3) (x : Cube r) {e : DeletionEdge (Fin n) r}
    (he : D.edgeActive e x = true) (s : ℝ) :
    let P := (numberedPolygon (show 3 ≤ n by omega) p).delete D hrot (by simpa using hn) x
    edgePoint (P.point (D.retainedEdgeStart x e he))
      (P.point (P.next (D.retainedEdgeStart x e he))) s =
        edgePoint (p (D.edgeStart e)) (p (D.edgeEnd e)) s := by
  have h := (D.active_edge_is_successor x e he).2
  change edgePoint (p (D.edgeStart e)) (p ((D.retainedNext x (D.retainedEdgeStart x e he)).val)) s = _
  change ((D.retainedNext x (D.retainedEdgeStart x e he)).val) = D.edgeEnd e at h
  rw [h]

theorem IndependentDeletion.regular_crossing_visits
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hreg : D.RegularGaussSlice p hp N j hj t) (x : Cube r)
    (cutVertex : D.Retained x) (b : DeletionGaussLabel D)
    (hb : (D.gaussMotion p hp N j hj).GeometricCrossing b t)
    (ha : D.gaussPool.active b x = true) :
    let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    let S := D.gaussMotion p hp N j hj
    ∀ e : Bool, P.edgeTime cutVertex (D.retainedEdgeStart x (S.edge (b,e))
      (D.active_branch p hp N j hj x (b,e) ha)) (S.position (b,e) t) ∈
        P.projectedVisitSet cutVertex N := by
  let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
  let S := D.gaussMotion p hp N j hj
  let vertex (e : Bool) : D.Retained x := D.retainedEdgeStart x (S.edge (b,e))
    (D.active_branch p hp N j hj x (b,e) ha)
  let time (e : Bool) := P.edgeTime cutVertex (vertex e) (S.position (b,e) t)
  have hδ := (hreg.2.1 b hb).1
  have hI := (hreg.2.1 b hb).2
  have hint (e : Bool) : S.position (b,e) t ∈ Ioo (0:ℝ) 1 := by
    cases e
    · exact hI.1
    · exact hI.2
  have hne : vertex false ≠ vertex true := by
    intro h
    have heq := D.active_edge_start_injective hn hrot x
      (D.active_branch p hp N j hj x (b,false) ha)
      (D.active_branch p hp N j hj x (b,true) ha) (congrArg Subtype.val h)
    exact (ne_of_lt b.property.1) (congrArg D.candidateRank heq)
  have htne : time false ≠ time true := by
    intro h
    have hidx : (P.orbitEnumeration cutVertex).symm (vertex false) ≠
        (P.orbitEnumeration cutVertex).symm (vertex true) :=
      fun hh => hne ((P.orbitEnumeration cutVertex).symm.injective hh)
    rcases lt_or_gt_of_ne hidx with hh | hh
    · have ht := (P.edgeTime_lt_iff cutVertex _ _ (hint false) (hint true)).mpr (Or.inl hh)
      exact (ne_of_lt ht) h
    · have ht := (P.edgeTime_lt_iff cutVertex _ _ (hint true) (hint false)).mpr (Or.inl hh)
      exact (ne_of_gt ht) h
  have hpoint (e : Bool) : P.periodicParam cutVertex (time e) =
      edgePoint (S.start (S.edge (b,e)) t) (S.finish (S.edge (b,e)) t) (S.position (b,e) t) := by
    rw [P.periodicParam_edge cutVertex (vertex e) ⟨_,Ioo_subset_Icc_self (hint e)⟩,
      lineMap_eq_edgePoint]
    exact D.retainedEdgeStart_point hn hrot (p t) x _ _
  have hpair : axialProject N j (P.periodicParam cutVertex (time false)) =
      axialProject N j (P.periodicParam cutVertex (time true)) := by
    rw [hpoint,hpoint]
    exact D.gaussEndpoint_at_intersection p hp N j hj hδ false
  have hg := hreg.deletion_projection D hn hrot p hp N j hj t x
  have hm (e : Bool) : time e ∈ Ico (0:ℝ) 1 :=
    P.edgeTime_mem_Ico cutVertex _ (Ioo_subset_Ico_self (hint e))
  change ∀ e : Bool, time e ∈ P.projectedVisitSet cutVertex N
  intro e
  cases e
  · exact P.projectedVisitSet_complete cutVertex j hg hj (hm false) (hm true) htne hpair
  · exact P.projectedVisitSet_complete cutVertex j hg hj (hm true) (hm false) htne.symm hpair.symm

/-- A regular represented diagram determines actual ordered parameters
on the long embedding obtained from the deletion polygon. -/
theorem IndependentDeletion.RegularGaussSlice.long_cut_complete_visits
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hgp : VertexGeneralPosition (p t)) (hreg : D.RegularGaussSlice p hp N j hj t)
    (x : Cube r) (B : DiagramData (DeletionGaussLabel D))
    (hrep : (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B) :
    let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    ∃ (cutVertex : D.Retained x) (cut : PolygonLongCut P cutVertex N j)
      (τ : ({b : DeletionGaussLabel D // B.present b = true} × Bool) → ℝ),
      Function.Injective τ ∧
      (∀ a b, B.before (a.1.val,a.2) (b.1.val,b.2) = true ↔ τ a < τ b) ∧
      (∀ b : {b : DeletionGaussLabel D // B.present b = true},
        pullProjection (cut.arc.long cut.coneBound (τ (b,false))) =
          pullProjection (cut.arc.long cut.coneBound (τ (b,true)))) ∧
      (∀ b : {b : DeletionGaussLabel D // B.present b = true}, ∃ u v : ProjectionPlane,
        HasDerivAt (fun z => pullProjection (cut.arc.long cut.coneBound z)) u (τ (b,false)) ∧
        HasDerivAt (fun z => pullProjection (cut.arc.long cut.coneBound z)) v (τ (b,true)) ∧
        pullPlaneDet u v ≠ 0 ∧
        B.direction b.val = decide (0 < cut.arc.long cut.coneBound (τ (b,false)) 2 -
          cut.arc.long cut.coneBound (τ (b,true)) 2) ∧
        B.sign b.val = decide (0 < (cut.arc.long cut.coneBound (τ (b,false)) 2 -
          cut.arc.long cut.coneBound (τ (b,true)) 2) * pullPlaneDet u v)) ∧
      (∀ u v, u ≠ v →
        pullProjection (cut.arc.long cut.coneBound u) = pullProjection (cut.arc.long cut.coneBound v) →
        ∃ b e, u = τ (b,e) ∧ v = τ (b,!e)) := by
  let P₀ := numberedPolygon (show 3 ≤ n by omega) (p t)
  let P := P₀.delete D hrot (by simpa using hn) x
  let S := D.gaussMotion p hp N j hj
  obtain ⟨cutVertex,horder⟩ := hreg.diagram_before_cut D hn hrot p hp N j hj t x B hrep
  have hs : P.HasSimpleEdges := P₀.delete_simple_edges hgp D hrot (by simpa using hn) x
  obtain ⟨cut⟩ := polygonLongCut_exists P cutVertex hs j
    (hreg.deletion_projection D hn hrot p hp N j hj t x) hj
  let A := {b : DeletionGaussLabel D // B.present b = true}
  have active (b : A) := ((hrep.1 b.val).mp b.property).2
  have crossing (b : A) := ((hrep.1 b.val).mp b.property).1
  let vertex (b : A × Bool) := D.retainedEdgeStart x (S.edge (b.1.val,b.2))
    (D.active_branch p hp N j hj x (b.1.val,b.2) (active b.1))
  let time (b : A × Bool) := P.edgeTime cutVertex (vertex b) (S.position (b.1.val,b.2) t)
  have visit_mem (b : A × Bool) : time b ∈ P.projectedVisitSet cutVertex N :=
    D.regular_crossing_visits hn hrot p hp N j hj t hreg x cutVertex b.1.val (crossing b.1) (active b.1) b.2
  let τ (b : A × Bool) := cut.visit (time b) (visit_mem b)
  have before (a b : A × Bool) : B.before (a.1.val,a.2) (b.1.val,b.2) = true ↔ τ a < τ b :=
    (horder (a.1.val,a.2) (b.1.val,b.2) a.1.property b.1.property).trans
      (cut.visit_order (visit_mem a) (visit_mem b)).symm
  refine ⟨cutVertex,cut,τ,?_,before,?_,?_,?_⟩
  · intro a b heq
    by_contra hab
    have hraw : (a.1.val,a.2) ≠ (b.1.val,b.2) := by
      intro h
      exact hab (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    have hlt : S.Before (a.1.val,a.2) (b.1.val,b.2) t ∨
        S.Before (b.1.val,b.2) (a.1.val,a.2) t := by
      by_cases he : S.edge (a.1.val,a.2) = S.edge (b.1.val,b.2)
      · have hp := hreg.2.2 (a.1.val,a.2) (b.1.val,b.2) (crossing a.1) (crossing b.1) he hraw
        rcases lt_or_gt_of_ne hp with h | h
        · exact Or.inl (Or.inr ⟨he,h⟩)
        · exact Or.inr (Or.inr ⟨he.symm,h⟩)
      · have hr : S.rank (S.edge (a.1.val,a.2)) ≠ S.rank (S.edge (b.1.val,b.2)) :=
          fun h => he (S.rank.injective h)
        rcases lt_or_gt_of_ne hr with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
    rcases hlt with h | h
    · have hτ := (before a b).mp
        ((hrep.2.1 a.1.val b.1.val a.1.property b.1.property a.2 b.2).mpr h)
      exact (ne_of_lt hτ) heq
    · have hτ := (before b a).mp
        ((hrep.2.1 b.1.val a.1.val b.1.property a.1.property b.2 a.2).mpr h)
      exact (ne_of_gt hτ) heq
  · intro b
    apply (cut.visit_pairs hj (visit_mem (b,false)) (visit_mem (b,true))).mpr
    have hI := (hreg.2.1 b.val (crossing b)).2
    have hpoint (e : Bool) : P.periodicParam cutVertex (time (b,e)) =
        edgePoint (S.start (S.edge (b.val,e)) t) (S.finish (S.edge (b.val,e)) t) (S.position (b.val,e) t) := by
      have hi : S.position (b.val,e) t ∈ Ioo (0:ℝ) 1 := by cases e; exact hI.1; exact hI.2
      rw [P.periodicParam_edge cutVertex (vertex (b,e)) ⟨_,Ioo_subset_Icc_self hi⟩,lineMap_eq_edgePoint]
      exact D.retainedEdgeStart_point hn hrot (p t) x _ _
    rw [hpoint,hpoint]
    exact D.gaussEndpoint_at_intersection p hp N j hj (hreg.2.1 b.val (crossing b)).1 false

  · intro b
    have hI := (hreg.2.1 b.val (crossing b)).2
    have start (e : Bool) : P.point (vertex (b,e)) = S.start (S.edge (b.val,e)) t := rfl
    have finish (e : Bool) : P.point (P.next (vertex (b,e))) = S.finish (S.edge (b.val,e)) t := by
      have h := (D.active_edge_is_successor x (S.edge (b.val,e))
        (D.active_branch p hp N j hj x (b.val,e) (active b))).2
      exact congrArg (p t) h
    have hδ : AxialCross.determinant N (P.point (vertex (b,false)))
        (P.point (P.next (vertex (b,false)))) (P.point (vertex (b,true)))
        (P.point (P.next (vertex (b,true)))) ≠ 0 := by
      rw [start,finish,start,finish]
      exact (hreg.2.1 b.val (crossing b)).1
    have he : axialProject N j (edgePoint (P.point (vertex (b,false)))
        (P.point (P.next (vertex (b,false)))) (S.position (b.val,false) t)) =
        axialProject N j (edgePoint (P.point (vertex (b,true)))
        (P.point (P.next (vertex (b,true)))) (S.position (b.val,true) t)) := by
      rw [start,finish,start,finish]
      exact D.gaussEndpoint_at_intersection p hp N j hj (hreg.2.1 b.val (crossing b)).1 false
    obtain ⟨u,v,hu,hv,hdir,hsgn⟩ := cut.crossing_writhe hj (vertex (b,false)) (vertex (b,true))
      hI.1 hI.2 (visit_mem (b,false)) (visit_mem (b,true)) he hδ
    obtain ⟨u',v',hu',hv',_,hzero⟩ := cut.crossing_tangent_sign hj (vertex (b,false))
      (vertex (b,true)) hI.1 hI.2 (visit_mem (b,false)) (visit_mem (b,true)) he
    have htrans : pullPlaneDet u v ≠ 0 := by
      rw [hu.unique hu',hv.unique hv']
      exact fun h => hδ (hzero.mp h)
    rw [start,finish,start,finish] at hdir hsgn
    refine ⟨u,v,hu,hv,htrans,?_,?_⟩
    · rw [hrep.2.2.2 b.val b.property]
      exact decide_eq_decide.mpr hdir.symm
    · rw [hrep.2.2.1 b.val b.property]
      exact decide_eq_decide.mpr hsgn.symm
  · intro z w hzw hproj
    have hg := hreg.deletion_projection D hn hrot p hp N j hj t x
    obtain ⟨i,k,u,v,hik,hu,hv,hz,hw,he⟩ :=
      P.periodic_projected_collision_pair cutVertex j hg hj (cut.originalTime_mem z)
        (cut.originalTime_mem w) (cut.originalTime_injective.ne hzw)
        ((cut.long_projection_iff hj z w).mp hproj)
    obtain ⟨b,ha,hor⟩ := P₀.delete_requires_gaussLabel D hrot (by simpa using hn) x hik
    have align (i k : D.Retained x) (u v : ℝ)
        (hi : D.edgeStart b.val.1 = i.val) (hk : D.edgeStart b.val.2 = k.val)
        (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
        (he : axialProject N j (edgePoint (P.point i) (P.point (P.next i)) u) =
          axialProject N j (edgePoint (P.point k) (P.point (P.next k)) v)) :
        ∃ q : A, time (q,false) = P.edgeTime cutVertex i u ∧
          time (q,true) = P.edgeTime cutVertex k v := by
      let branch (e : Bool) := D.retainedEdgeStart x (S.edge (b,e))
        (D.active_branch p hp N j hj x (b,e) ha)
      have hf : branch false = i := Subtype.ext hi
      have ht : branch true = k := Subtype.ext hk
      rw [← hf,← ht] at he
      have hvtx (e : Bool) (l : ℝ) :
          edgePoint (P.point (branch e)) (P.point (P.next (branch e))) l =
          edgePoint (S.start (S.edge (b,e)) t) (S.finish (S.edge (b,e)) t) l :=
        D.retainedEdgeStart_point hn hrot (p t) x _ _
      rw [hvtx,hvtx] at he
      have hc : S.GeometricCrossing b t := ⟨u,hu,v,hv,he⟩
      have hh := (AxialCross.projected_intersection_iff N _ _ _ _ j hj
        (hreg.2.1 b hc).1 u v).mp he
      let q : A := ⟨b,(hrep.1 b).mpr ⟨hc,ha⟩⟩
      refine ⟨q,?_,?_⟩
      · change P.edgeTime cutVertex (branch false) (S.position (b,false) t) = _
        rw [hf]
        exact congrArg _ hh.1.symm
      · change P.edgeTime cutVertex (branch true) (S.position (b,true) t) = _
        rw [ht]
        exact congrArg _ hh.2.symm
    have match_visit (q : A × Bool) (l : ℝ) (h : cut.originalTime l = time q) : l = τ q :=
      cut.originalTime_injective (h.trans (cut.originalTime_visit (visit_mem q)).symm)
    rcases hor with ⟨hi,hk⟩ | ⟨hk,hi⟩
    · obtain ⟨q,hf,ht⟩ := align i k u v hi hk hu hv he
      exact ⟨q,false,match_visit _ _ (hz.trans hf.symm),match_visit _ _ (hw.trans ht.symm)⟩
    · obtain ⟨q,hf,ht⟩ := align k i v u hk hi hv hu he.symm
      exact ⟨q,true,match_visit _ _ (hz.trans ht.symm),match_visit _ _ (hw.trans hf.symm)⟩

theorem IndependentDeletion.RegularGaussSlice.long_cut_ordered_visits
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hgp : VertexGeneralPosition (p t)) (hreg : D.RegularGaussSlice p hp N j hj t)
    (x : Cube r) (B : DiagramData (DeletionGaussLabel D))
    (hrep : (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B) :
    let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    ∃ (cutVertex : D.Retained x) (cut : PolygonLongCut P cutVertex N j)
      (τ : ({b : DeletionGaussLabel D // B.present b = true} × Bool) → ℝ),
      Function.Injective τ ∧
      (∀ a b, B.before (a.1.val,a.2) (b.1.val,b.2) = true ↔ τ a < τ b) ∧
      (∀ b : {b : DeletionGaussLabel D // B.present b = true},
        pullProjection (cut.arc.long cut.coneBound (τ (b,false))) =
          pullProjection (cut.arc.long cut.coneBound (τ (b,true)))) ∧
      (∀ b : {b : DeletionGaussLabel D // B.present b = true}, ∃ u v : ProjectionPlane,
        HasDerivAt (fun z => pullProjection (cut.arc.long cut.coneBound z)) u (τ (b,false)) ∧
        HasDerivAt (fun z => pullProjection (cut.arc.long cut.coneBound z)) v (τ (b,true)) ∧
        B.direction b.val = decide (0 < cut.arc.long cut.coneBound (τ (b,false)) 2 -
          cut.arc.long cut.coneBound (τ (b,true)) 2) ∧
        B.sign b.val = decide (0 < (cut.arc.long cut.coneBound (τ (b,false)) 2 -
          cut.arc.long cut.coneBound (τ (b,true)) 2) * pullPlaneDet u v)) := by
  obtain ⟨a,c,τ,hi,ho,hp,hs,_⟩ := hreg.long_cut_complete_visits D hn hrot p hp N j hj t hgp x B hrep
  refine ⟨a,c,τ,hi,ho,hp,?_⟩
  intro b
  obtain ⟨u,v,hu,hv,_,hdir,hsgn⟩ := hs b
  exact ⟨u,v,hu,hv,hdir,hsgn⟩

end
end KnotRemanence
