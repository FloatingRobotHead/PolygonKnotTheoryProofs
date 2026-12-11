import DeletionClocks
namespace KnotRemanence.Oriented.Progress
open Set Topology OnePoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem polygon_clock_numbering {I : Type*} [Fintype I] [TopologicalSpace I]
    [DiscreteTopology I] (P : CyclicPolygon I Point3) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ I) (hr : ∀ i, e (finRotate m i) = P.next (e i)) :
    polygon hm (P.point ∘ e) = closedSource 1 0 (P.periodicParam (e ⟨0,by omega⟩)) := by
  let hcard : Fintype.card I = m := (Fintype.card_congr e).symm.trans (Fintype.card_fin m)
  let e' := (finCongr hcard).trans e
  have rotate {v w : ℕ} (h : v = w) (i : Fin v) :
      finCongr h (finRotate v i) = finRotate w (finCongr h i) := by subst w; rfl
  have he (i) : e' (finRotate _ i) = P.next (e' i) := by
    change e (finCongr hcard (finRotate _ i)) = _
    rw [rotate,hr]
    rfl
  let a := e ⟨0,by omega⟩
  have orbit : P.orbitEnumeration a = e' := P.orbitEnumeration_of_rotation e' he
  let Q := numberedPolygon hm (P.point ∘ e)
  let z : Fin m := ⟨0,by omega⟩
  rw [EndpointAudit.polygon_eq_periodic]
  funext x
  let t := (AddCircle.equivIco (1:ℝ) 0 x).val
  have ht : t ∈ Ico 0 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 x).property
  change Q.periodicParam z t = P.periodicParam a t
  obtain ⟨i,s,_,eqt⟩ := Q.exists_edgeTime z ht
  have sameTime : Q.edgeTime z i s = P.edgeTime a (e i) s := by
    rw [CyclicPolygon.edgeTime,CyclicPolygon.edgeTime,orbit,EndpointAudit.numbered_clock_index hm]
    simp [e',hcard]
  rw [eqt,Q.periodicParam_edge,sameTime,P.periodicParam_edge]
  change AffineMap.lineMap _ (P.point (e (finRotate m i))) _ = _
  rw [hr]; rfl

theorem cut_of_numbering {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    {P : CyclicPolygon I Point3} {a : I} {N : Point3} {j : Fin 3}
    (cut : PolygonLongCut P a N j) (hj : N j ≠ 0) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ I) (hr : ∀ i, e (finRotate m i) = P.next (e i)) :
    ClosesTo (cut.arc.long cut.coneBound) (polygon hm (P.point ∘ e)) := by
  rw [polygon_clock_numbering P hm e hr]
  obtain ⟨δ,hδ⟩ := periodic_rebase P a (e ⟨0,by omega⟩)
  apply (polygon_cut_closes cut hj).of_shift (s := δ)
  intro t
  rw [closedSource_periodic_coe _ (P.periodicParam_periodic _),
    closedSource_periodic_coe _ (P.periodicParam_periodic _),hδ]

theorem deletion_cut_closes {n r : ℕ} (hn : 5 ≤ n) (D : IndependentDeletion (Fin n) r)
    (hrot : D.next = finRotate n) (p : Fin n → Point3) (x : Cube r)
    (a : D.Retained x) (N : Point3) (j : Fin 3) (hj : N j ≠ 0)
    (cut : PolygonLongCut ((numberedPolygon (by omega) p).delete D hrot (by simpa using hn) x) a N j) :
    ClosesTo (cut.arc.long cut.coneBound) (deletionCurve hn D p x) := by
  classical
  unfold deletionCurve
  split
  · rename_i hx
    subst x
    let e : Fin n ≃ D.Retained (zeroCube r) :=
      ⟨fun i => ⟨i,D.removed_zero i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    apply cut_of_numbering cut hj (by omega : 3 ≤ n) e
    intro i
    apply Subtype.ext
    simp [e,CyclicPolygon.delete,IndependentDeletion.retainedNext,
      IndependentDeletion.nextIndex,D.removed_zero,hrot]
  · apply cut_of_numbering cut hj _ (D.retainedIndexOrder x)
    exact D.retainedIndexOrder_next hn hrot x

set_option maxHeartbeats 1100000 in
/-- An oriented long-knot formula requires no polygon or deletion data.
Its compatibility condition names the original parametrized knot. -/
theorem on_deletion_polygons {G : Type*} [AddCommGroup G] (d : ℕ)
    (v : Curve → G) (longValue : (ℝ → PullSpace) → G) (weight : ArrowShape → G)
    (closure : ∀ (f : ℝ → PullSpace) (K : Curve), IsEmbedding f → ClosesTo f K → longValue f = extended (fun J => v J - v unknot) K)
    (formula : ∀ {A : Type} [Fintype A] [DecidableEq A] (f : ℝ → PullSpace)
      (B : DiagramData A), RealizesLongDiagram f B → longValue f = shapeValue weight d B) :
    BoundedPolygonGaussFormula d (extended (fun J => v J - v unknot)) weight := by
  intro n r hn D hrot p hp N j hj t gp reg x B rep
  obtain ⟨a,cut,realizes⟩ := reg.realizes_long_diagram D hn hrot p hp N j hj t gp x B rep
  exact (closure (cut.arc.long cut.coneBound) (deletionCurve hn D (p t) x) realizes.1 (deletion_cut_closes hn D hrot (p t) x a N j hj cut)).symm.trans
    (@formula (DeletionGaussLabel D) (Fintype.ofFinite _) _ (cut.arc.long cut.coneBound) B realizes)

#print axioms deletion_cut_closes
#print axioms on_deletion_polygons
end
end KnotRemanence.Oriented.Progress
