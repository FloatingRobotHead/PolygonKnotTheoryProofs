import SmoothPolygonIntegration
namespace KnotRemanence.Oriented.Progress
open Set Topology PolygonRounding
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
/- The source comparison in SmoothPolygonIntegration has private visibility.
Use its numbering and rebasing argument with the same increasing circle clock. -/
private theorem numbering_clock {I : Type*} [Fintype I] [TopologicalSpace I]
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

private theorem numbering_shift {I : Type*} [Fintype I] [TopologicalSpace I]
    [DiscreteTopology I] (P : CyclicPolygon I Point3) (a : I) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ I) (hr : ∀ i, e (finRotate m i) = P.next (e i)) :
    ∃ δ : ℝ, ∀ t : ℝ, P.periodicParam a t = polygon hm (P.point ∘ e) ((δ+t : ℝ) : AddCircle (1:ℝ)) := by
  rw [numbering_clock P hm e hr]
  obtain ⟨δ,h⟩ := periodic_rebase P a (e ⟨0,by omega⟩)
  exact ⟨δ,fun t => (h t).trans (closedSource_periodic_coe _ (P.periodicParam_periodic _) _).symm⟩

theorem deletion_numbering_shift (T : DeletionTest) (a : T.D.Retained T.x) :
    let Q := (numberedPolygon (by have := T.hn; omega) (T.p T.t)).delete T.D T.rotation (by simpa using T.hn) T.x
    ∃ δ : ℝ, ∀ t : ℝ, Q.periodicParam a t = T.curve ((δ+t : ℝ) : AddCircle (1:ℝ)) := by
  intro Q
  unfold DeletionTest.curve deletionCurve
  split
  · rename_i hx
    let e : Fin T.n ≃ T.D.Retained T.x :=
      ⟨fun i => ⟨i,by rw [hx]; exact T.D.removed_zero i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    apply numbering_shift Q a (by have := T.hn; omega : 3 ≤ T.n) e
    intro i
    apply Subtype.ext
    change finRotate T.n i = T.D.nextIndex T.x (e i).val
    simp [e,hx,IndependentDeletion.nextIndex,T.D.removed_zero,T.rotation]
  · exact numbering_shift Q a _ (T.D.retainedIndexOrder T.x) (T.D.retainedIndexOrder_next T.hn T.rotation T.x)


abbrev DeletionTest.keptPolygon (T : DeletionTest) :=
  (numberedPolygon (by have := T.hn; omega) (T.p T.t)).delete T.D T.rotation (by simpa using T.hn) T.x

/-- In ordinary three-space the framed, translated and rebased rounded deletion
is the same oriented knot as the original numbered deletion curve. -/
theorem rounded_deletion_type (T : DeletionTest) (a : T.D.Retained T.x)
    (D : PolygonLongCut T.keptPolygon a T.N T.j) (M : RoundedClosed T.keptPolygon T.N T.j a D.cut) :
    SameOrientedType (closedSource 1 0 (framed D M.f)) T.curve := by
  obtain ⟨δ,shift⟩ := deletion_numbering_shift T a
  let c := δ+D.cut
  let e := Homeomorph.addLeft (c : AddCircle (1:ℝ))
  let F := (M.motion.trans D.frame).trans (cutTranslation (-(D.frame.homeomorph 1 (M.f D.cut))))
  refine ⟨e,⟨fun t => c+t,fun _ _ h => add_lt_add_right h _,fun _ => (add_assoc ..).symm,
    fun _ => (AddCircle.coe_add ..).symm⟩,ambientRelated_symm ⟨F,?_⟩⟩
  intro x
  let t := (AddCircle.equivIco (1:ℝ) 0 x).val
  have ex : (t : AddCircle (1:ℝ)) = x := AddCircle.coe_equivIco
  have source : (T.curve ∘ e) x = T.keptPolygon.periodicParam a (D.cut+t) := by
    rw [shift]
    change T.curve ((c : AddCircle (1:ℝ)) + x) = _
    rw [← ex,← AddCircle.coe_add]
    congr 2
    exact add_assoc .. 
  rw [source]
  change D.frame.homeomorph 1 (M.motion.homeomorph 1 _) + ((1:unitInterval):ℝ) •
    (-(D.frame.homeomorph 1 (M.f D.cut))) = framed D M.f t
  rw [M.endpoint,show ((1:unitInterval):ℝ) = 1 from rfl,one_smul]
  rfl

#print axioms rounded_deletion_type
end
end KnotRemanence.Oriented.Progress
