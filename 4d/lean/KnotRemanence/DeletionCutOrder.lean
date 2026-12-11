module

public import KnotRemanence.PolygonTraversalOrder
public import KnotRemanence.PolygonLongCutSigns

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {n r : ℕ}

def IndependentDeletion.retainedEdgeStart (D : IndependentDeletion (Fin n) r)
    (x : Cube r) (e : DeletionEdge (Fin n) r) (he : D.edgeActive e x = true) : D.Retained x :=
  ⟨D.edgeStart e,(D.active_edge_is_successor x e he).1⟩

theorem IndependentDeletion.active_candidateRank_lt_iff (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hrot : D.next = finRotate n) (x : Cube r)
    {e f : DeletionEdge (Fin n) r} (he : D.edgeActive e x = true) (hf : D.edgeActive f x = true) :
    D.candidateRank e < D.candidateRank f ↔ D.edgeStart e < D.edgeStart f := by
  constructor
  · intro h
    rcases lt_trichotomy (D.edgeStart e) (D.edgeStart f) with hh | hh | hh
    · exact hh
    · have heq := D.active_edge_start_injective hn hrot x he hf hh
      exact (lt_irrefl _ (heq ▸ h)).elim
    · exact (lt_asymm h (D.candidateRank_lt_of_start_lt hh)).elim
  · exact D.candidateRank_lt_of_start_lt

theorem IndependentDeletion.active_edgeTime_order
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : Fin n → Point3) (x : Cube r) (a : D.Retained x)
    (horder : ∀ i k : D.Retained x,
      (((numberedPolygon (show 3 ≤ n by omega) p).delete D hrot (by simpa using hn) x).orbitEnumeration a).symm i <
      (((numberedPolygon (show 3 ≤ n by omega) p).delete D hrot (by simpa using hn) x).orbitEnumeration a).symm k ↔ i.val < k.val)
    {e f : DeletionEdge (Fin n) r} (he : D.edgeActive e x = true) (hf : D.edgeActive f x = true)
    {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    let P := (numberedPolygon (show 3 ≤ n by omega) p).delete D hrot (by simpa using hn) x
    P.edgeTime a (D.retainedEdgeStart x e he) s < P.edgeTime a (D.retainedEdgeStart x f hf) t ↔
      D.candidateRank e < D.candidateRank f ∨ (e = f ∧ s < t) := by
  let P := (numberedPolygon (show 3 ≤ n by omega) p).delete D hrot (by simpa using hn) x
  change P.edgeTime a (D.retainedEdgeStart x e he) s <
    P.edgeTime a (D.retainedEdgeStart x f hf) t ↔ _
  rw [P.edgeTime_lt_iff a _ _ hs ht,horder,D.active_candidateRank_lt_iff hn hrot x he hf]
  have heq : D.retainedEdgeStart x e he = D.retainedEdgeStart x f hf ↔ e = f :=
    ⟨fun h => D.active_edge_start_injective hn hrot x he hf (congrArg Subtype.val h),
      fun h => by subst f; rfl⟩
  rw [heq]
  rfl

theorem IndependentDeletion.active_branch (D : IndependentDeletion (Fin n) r)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (x : Cube r)
    (a : DeletionGaussLabel D × Bool) (ha : D.gaussPool.active a.1 x = true) :
    D.edgeActive ((D.gaussMotion p hp N j hj).edge a) x = true := by
  obtain ⟨a,b⟩ := a
  obtain ⟨hl,hr⟩ := (D.gaussPool_active a x).mp ha
  cases b
  · exact hl
  · exact hr

/-- The Boolean endpoint order in an existing regular `DiagramData`
record is exactly the order on the actual periodic deletion polygon.
The chosen start is the smallest retained vertex. -/
theorem IndependentDeletion.RegularGaussSlice.diagram_before_cut
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hreg : D.RegularGaussSlice p hp N j hj t) (x : Cube r)
    (B : DiagramData (DeletionGaussLabel D))
    (hrep : (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B) :
    let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    let S := D.gaussMotion p hp N j hj
    ∃ cutVertex : D.Retained x, ∀ a b : DeletionGaussLabel D × Bool,
      ∀ (ha : B.present a.1 = true) (hb : B.present b.1 = true),
      B.before a b = true ↔
        P.edgeTime cutVertex (D.retainedEdgeStart x (S.edge a)
          (D.active_branch p hp N j hj x a ((hrep.1 a.1).mp ha).2)) (S.position a t) <
        P.edgeTime cutVertex (D.retainedEdgeStart x (S.edge b)
          (D.active_branch p hp N j hj x b ((hrep.1 b.1).mp hb).2)) (S.position b t) := by
  let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
  let S := D.gaussMotion p hp N j hj
  obtain ⟨cutVertex,horder⟩ := D.retained_clock_order hn hrot (p t) x
  refine ⟨cutVertex,fun a b ha hb => ?_⟩
  have ha' := (hrep.1 a.1).mp ha
  have hb' := (hrep.1 b.1).mp hb
  have hint (c : DeletionGaussLabel D × Bool) (hc : S.GeometricCrossing c.1 t) :
      S.position c t ∈ Ioo (0:ℝ) 1 := by
    have h := (hreg.2.1 c.1 hc).2
    cases hh : c.2
    · simpa only [← hh] using h.1
    · simpa only [← hh] using h.2
  rw [hrep.2.1 a.1 b.1 ha hb a.2 b.2]
  exact (D.active_edgeTime_order hn hrot (p t) x cutVertex horder _ _
    (hint a ha'.1) (hint b hb'.1)).symm

end
end KnotRemanence
