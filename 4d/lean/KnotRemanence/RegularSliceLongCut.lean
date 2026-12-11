module

public import KnotRemanence.PolygonLongCut
public import KnotRemanence.DeletionGaussCompleteness
public import KnotRemanence.OrderedDeletionWitnesses

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {n r : ℕ}

theorem AxialCross.determinant_swap (N A B C D : Point3) :
    AxialCross.determinant N C D A B = -AxialCross.determinant N A B C D := by
  unfold AxialCross.determinant scalarTriple
  ring

/-- The exact regular-slice assumptions already used by the final
compression theorem imply the geometric projection assumptions for every
deletion state. No new generic projection assumption is added. -/
theorem IndependentDeletion.RegularGaussSlice.deletion_projection
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hreg : D.RegularGaussSlice p hp N j hj t) (x : Cube r) :
    ((numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot
      (by simpa using hn) x).RegularAxialProjection N j := by
  let P := numberedPolygon (show 3 ≤ n by omega) (p t)
  let Q := P.delete D hrot (by simpa using hn) x
  let S := D.gaussMotion p hp N j hj
  refine ⟨fun q hq => hreg.1 (Subtype.val ∘ q) (Subtype.val_injective.comp hq),?_⟩
  have pair (a : DeletionGaussLabel D) (i k : D.Retained x)
      (ha : D.gaussPool.active a x = true)
      (hi : D.edgeStart a.val.1 = i.val) (hk : D.edgeStart a.val.2 = k.val)
      (hc : Q.ProjectedInteriorsMeet (axialProject N j) i k) :
      AxialCross.determinant N (Q.point i) (Q.point (Q.next i))
        (Q.point k) (Q.point (Q.next k)) ≠ 0 := by
    obtain ⟨hL,hR⟩ := (D.gaussPool_active a x).mp ha
    have hL' := (D.active_edge_is_successor x a.val.1 hL).2
    have hR' := (D.active_edge_is_successor x a.val.2 hR).2
    rw [hi] at hL'
    rw [hk] at hR'
    change (Q.next i).val = D.edgeEnd a.val.1 at hL'
    change (Q.next k).val = D.edgeEnd a.val.2 at hR'
    have hg : S.GeometricCrossing a t := by
      change ∃ s ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1,
        axialProject N j (edgePoint (p t (D.edgeStart a.val.1)) (p t (D.edgeEnd a.val.1)) s) =
          axialProject N j (edgePoint (p t (D.edgeStart a.val.2)) (p t (D.edgeEnd a.val.2)) u)
      rw [hi,hk,← hL',← hR']
      exact hc
    have hd := (hreg.2.1 a hg).1
    change AxialCross.determinant N (p t (D.edgeStart a.val.1)) (p t (D.edgeEnd a.val.1))
      (p t (D.edgeStart a.val.2)) (p t (D.edgeEnd a.val.2)) ≠ 0 at hd
    rw [hi,hk,← hL',← hR'] at hd
    exact hd
  intro i k hik s u hs hu he
  have hc : Q.ProjectedInteriorsMeet (axialProject N j) i k := ⟨s,hs,u,hu,he⟩
  obtain ⟨a,ha,hor⟩ := P.delete_requires_gaussLabel D hrot (by simpa using hn) x hik
  rcases hor with ⟨hi,hk⟩ | ⟨hk,hi⟩
  · exact pair a i k ha hi hk hc
  · have hd := pair a k i ha hk hi ((Q.projectedInteriorsMeet_comm _ _ _).mp hc)
    rw [AxialCross.determinant_swap,neg_ne_zero] at hd
    exact hd

/-- Every regular generic deletion slice in `BoundedPolygonGaussFormula`
is the compactified closure of an explicitly constructed long embedding. -/
theorem IndependentDeletion.RegularGaussSlice.long_cut
    (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hgp : VertexGeneralPosition (p t)) (hreg : D.RegularGaussSlice p hp N j hj t)
    (x : Cube r) (a : D.Retained x) :
    ∃ (A : FlatCutCurve) (C : ℝ) (H : AmbientIsotopy (OnePoint PullSpace)),
      IsEmbedding (A.long C) ∧ (∀ u ≤ -A.radius, A.long C u = pullPoint u 0 0) ∧
      (∀ u ≥ A.radius, A.long C u = pullPoint u 0 0) ∧
      H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) ''
        ((numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot
          (by simpa using hn) x).trace =
        insert OnePoint.infty (((↑) : PullSpace → OnePoint PullSpace) '' range (A.long C)) := by
  let P := numberedPolygon (show 3 ≤ n by omega) (p t)
  let Q := P.delete D hrot (by simpa using hn) x
  have hs : Q.HasSimpleEdges := P.delete_simple_edges hgp D hrot (by simpa using hn) x
  have hg : Q.RegularAxialProjection N j :=
    hreg.deletion_projection D hn hrot p hp N j hj t x
  obtain ⟨hv,c,C,A,H,hc,hA,hm,hcone,hemb,hl,hr,hH⟩ := Q.axial_long_cut a hs j hg hj
  exact ⟨A,C,H,hemb,hl,hr,hH⟩

end
end KnotRemanence
