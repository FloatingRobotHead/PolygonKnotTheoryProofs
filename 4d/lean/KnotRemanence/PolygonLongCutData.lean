module

public import KnotRemanence.RegularSliceLongCut

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]

/-- Geometric output of the proved polygon cut, packaged for the Gauss-data
comparison. These fields are constructed by `polygonLongCut_exists`. -/
structure PolygonLongCut (P : CyclicPolygon I Point3) (a : I) (N : Point3) (j : Fin 3) where
  velocity_ne : pullComplex (P.axialVelocity a N j) ≠ 0
  cut : ℝ
  coneBound : ℝ
  arc : FlatCutCurve
  closure : AmbientIsotopy (OnePoint PullSpace)
  cut_mem : cut ∈ Ioo 0 (Fintype.card I : ℝ)⁻¹
  source : ∀ t, arc.curve t =
    (cutFrame (P.axialParam a N j 0) (P.axialVelocity a N j) velocity_ne).homeomorph 1
      (P.axialParam a N j (cut+t)) -
    (cutFrame (P.axialParam a N j 0) (P.axialVelocity a N j) velocity_ne).homeomorph 1
      (P.axialParam a N j cut)
  visits : ∀ t ∈ P.projectedVisitSet a N, t-cut ∈ Ioo arc.radius⁻¹ (1-arc.radius⁻¹)
  cone : ∀ t ∈ Ioo (0:ℝ) 1, (arc.curve t) 2^2 ≤ coneBound^2 * cutPlaneSquare (arc.curve t)
  closure_trace : closure.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' P.trace =
    insert OnePoint.infty (((↑) : PullSpace → OnePoint PullSpace) '' range (arc.long coneBound))

theorem polygonLongCut_exists (P : CyclicPolygon I Point3) (a : I)
    (hp : P.HasSimpleEdges) {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j)
    (hj : N j ≠ 0) : Nonempty (PolygonLongCut P a N j) := by
  obtain ⟨hv,c,C,A,H,hc,hA,hm,hcone,hemb,hl,hr,hH⟩ := P.axial_long_cut a hp j g hj
  exact ⟨⟨hv,c,C,A,H,hc,hA,hm,hcone,hH⟩⟩

namespace PolygonLongCut
variable {P : CyclicPolygon I Point3} {a : I} {N : Point3} {j : Fin 3}
  (D : PolygonLongCut P a N j)

def frame : AmbientIsotopy PullSpace :=
  cutFrame (P.axialParam a N j 0) (P.axialVelocity a N j) D.velocity_ne

theorem shifted_mem {t : ℝ} (ht : t ∈ P.projectedVisitSet a N) :
    t-D.cut ∈ Ioo (0:ℝ) 1 := by
  have h := D.visits t ht
  have hr : 0 < D.arc.radius⁻¹ := inv_pos.mpr (by linarith [D.arc.radius_gt])
  exact ⟨hr.trans h.1,by linarith [h.2]⟩

def visit (t : ℝ) (ht : t ∈ P.projectedVisitSet a N) : ℝ :=
  (longCutParameters D.arc.radius_gt).symm ⟨t-D.cut,D.shifted_mem ht⟩

theorem visit_order {s t : ℝ} (hs : s ∈ P.projectedVisitSet a N)
    (ht : t ∈ P.projectedVisitSet a N) : D.visit s hs < D.visit t ht ↔ s < t := by
  rw [visit,visit,longCutParameters_preserves_endpoint_order]
  exact sub_lt_sub_iff_right D.cut

theorem source_at_visit {t : ℝ} (ht : t ∈ P.projectedVisitSet a N) :
    D.arc.curve (t-D.cut) = D.frame.homeomorph 1 (P.axialParam a N j t) -
      D.frame.homeomorph 1 (P.axialParam a N j D.cut) := by
  rw [D.source,add_sub_cancel]
  rfl

theorem visit_pairs (hj : N j ≠ 0) {s t : ℝ}
    (hs : s ∈ P.projectedVisitSet a N) (ht : t ∈ P.projectedVisitSet a N) :
    pullProjection (D.arc.long D.coneBound (D.visit s hs)) =
      pullProjection (D.arc.long D.coneBound (D.visit t ht)) ↔
    axialProject N j (P.periodicParam a s) = axialProject N j (P.periodicParam a t) := by
  rw [visit,visit,D.arc.long_same_projected_pairs D.cone]
  rw [D.source_at_visit hs,D.source_at_visit ht]
  have hsub (p q w : PullSpace) : pullProjection (p-w) = pullProjection (q-w) ↔
      pullProjection p = pullProjection q := by
    change (p 0-w 0,p 1-w 1) = (q 0-w 0,q 1-w 1) ↔ (p 0,p 1) = (q 0,q 1)
    simp only [Prod.mk.injEq,sub_left_inj]
  rw [hsub]
  unfold frame
  rw [cutFrame_same_fibers]
  exact axialLongLinear_same_fibers hj _ _

theorem visit_heights (hj : N j ≠ 0) {s t : ℝ}
    (hs : s ∈ P.projectedVisitSet a N) (ht : t ∈ P.projectedVisitSet a N)
    (he : axialProject N j (P.periodicParam a s) = axialProject N j (P.periodicParam a t)) :
    D.arc.long D.coneBound (D.visit s hs) 2 < D.arc.long D.coneBound (D.visit t ht) 2 ↔
      P.periodicParam a s j/N j < P.periodicParam a t j/N j := by
  have hp : pullProjection (P.axialParam a N j s) = pullProjection (P.axialParam a N j t) :=
    (axialLongLinear_same_fibers hj _ _).mpr he
  have hpair : pullProjection (D.arc.curve (s-D.cut)) = pullProjection (D.arc.curve (t-D.cut)) := by
    have h := (D.visit_pairs hj hs ht).mpr he
    exact (D.arc.long_same_projected_pairs D.cone _ _).mp h
  rw [visit,visit,D.arc.long_same_height_order D.cone _ _ hpair]
  rw [D.source_at_visit hs,D.source_at_visit ht]
  change D.frame.homeomorph 1 (P.axialParam a N j s) 2 -
      D.frame.homeomorph 1 (P.axialParam a N j D.cut) 2 <
    D.frame.homeomorph 1 (P.axialParam a N j t) 2 -
      D.frame.homeomorph 1 (P.axialParam a N j D.cut) 2 ↔ _
  rw [sub_lt_sub_iff_right]
  unfold frame
  rw [cutFrame_same_height_order _ _ _ hp]
  simp only [CyclicPolygon.axialParam,axialLongLinear_height]

end PolygonLongCut
end
end KnotRemanence
