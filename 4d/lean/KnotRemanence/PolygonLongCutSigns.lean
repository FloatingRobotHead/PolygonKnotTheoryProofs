module

public import KnotRemanence.PolygonLongCutData

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]

theorem CyclicPolygon.axialParam_hasDerivAt (P : CyclicPolygon I Point3) (a i : I)
    (N : Point3) (j : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (P.axialParam a N j)
      (axialLongLinear N j ((Fintype.card I : ℝ) • (P.point (P.next i)-P.point i)))
      (P.edgeTime a i s) :=
  (axialLongLinear N j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    (P.periodicParam_hasDerivAt a i hs)

namespace PolygonLongCut
variable {P : CyclicPolygon I Point3} {a : I} {N : Point3} {j : Fin 3}
  (D : PolygonLongCut P a N j)

def frameCoefficient (_D : PolygonLongCut P a N j) : ℂ := cutFrameMultiplier (pullComplex (P.axialVelocity a N j)) 1

def edgeTangent (i : I) : ProjectionPlane :=
  cutFramePlanarLinear D.frameCoefficient
    (pullProjection (axialLongLinear N j ((Fintype.card I : ℝ) • (P.point (P.next i)-P.point i))))

theorem arc_edge_tangent (i : I) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => pullProjection (D.arc.curve z)) (D.edgeTangent i)
      (P.edgeTime a i s-D.cut) := by
  let t := P.edgeTime a i s-D.cut
  let u := axialLongLinear N j ((Fintype.card I : ℝ) • (P.point (P.next i)-P.point i))
  have hd : HasDerivAt (P.axialParam a N j) u (D.cut+t) := by
    simpa only [t,add_sub_cancel] using P.axialParam_hasDerivAt a i N j hs
  have hc : HasDerivAt (fun z => P.axialParam a N j (D.cut+z)) u t := by
    convert hd.scomp t ((hasDerivAt_id t).const_add D.cut) using 1 <;> first | rfl | simp only [one_smul]
  have hcoord (k : Fin 3) : HasDerivAt (fun z => P.axialParam a N j (D.cut+z) k) (u k) t :=
    (ContinuousLinearMap.proj k : PullSpace →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hc
  have hf := cutFrame_projected_tangent (P.axialParam a N j 0) (P.axialVelocity a N j)
    D.velocity_ne (fun z => P.axialParam a N j (D.cut+z)) (pullProjection u) (hcoord 0) (hcoord 1)
  have h := hf.sub_const (pullProjection (D.frame.homeomorph 1 (P.axialParam a N j D.cut)))
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun z => by dsimp only; rw [D.source]; rfl)

theorem edgeTangent_det (hj : N j ≠ 0) (i k : I) :
    pullPlaneDet (D.edgeTangent i) (D.edgeTangent k) =
      (‖D.frameCoefficient‖^2 * (Fintype.card I : ℝ)^2) *
        AxialCross.determinant N (P.point i) (P.point (P.next i))
          (P.point k) (P.point (P.next k)) := by
  unfold edgeTangent
  rw [cutFramePlanarLinear_det,axialLongLinear_plane_det hj]
  simp only [AxialCross.determinant,scalarTriple,Pi.smul_apply,smul_eq_mul]
  ring

theorem edgeTangent_scale_pos : 0 < ‖D.frameCoefficient‖^2 * (Fintype.card I : ℝ)^2 :=
  mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (cutFrameMultiplier_ne_zero D.velocity_ne 1)))
    (sq_pos_of_pos P.card_pos_real)

/-- At any actual polygon crossing the long cut has differentiable,
transverse projected branches with the same oriented determinant sign. -/
theorem crossing_tangent_sign (hj : N j ≠ 0) (i k : I) {s t : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hS : P.edgeTime a i s ∈ P.projectedVisitSet a N)
    (hT : P.edgeTime a k t ∈ P.projectedVisitSet a N)
    (he : axialProject N j (edgePoint (P.point i) (P.point (P.next i)) s) =
      axialProject N j (edgePoint (P.point k) (P.point (P.next k)) t)) :
    ∃ u v : ProjectionPlane,
      HasDerivAt (fun z => pullProjection (D.arc.long D.coneBound z)) u (D.visit _ hS) ∧
      HasDerivAt (fun z => pullProjection (D.arc.long D.coneBound z)) v (D.visit _ hT) ∧
      (0 < pullPlaneDet u v ↔ 0 < AxialCross.determinant N (P.point i) (P.point (P.next i))
        (P.point k) (P.point (P.next k))) ∧
      (pullPlaneDet u v = 0 ↔ AxialCross.determinant N (P.point i) (P.point (P.next i))
        (P.point k) (P.point (P.next k)) = 0) := by
  have hpair : axialProject N j (P.periodicParam a (P.edgeTime a i s)) =
      axialProject N j (P.periodicParam a (P.edgeTime a k t)) := by
    rw [P.periodicParam_edge a i ⟨s,Ioo_subset_Icc_self hs⟩,
      P.periodicParam_edge a k ⟨t,Ioo_subset_Icc_self ht⟩,lineMap_eq_edgePoint,lineMap_eq_edgePoint]
    exact he
  have ha : pullProjection (D.arc.curve (P.edgeTime a i s-D.cut)) =
      pullProjection (D.arc.curve (P.edgeTime a k t-D.cut)) :=
    (D.arc.long_same_projected_pairs D.cone _ _).mp ((D.visit_pairs hj hS hT).mpr hpair)
  have hdi := D.arc_edge_tangent i hs
  have hdk := D.arc_edge_tangent k ht
  have coord {f : ℝ → ProjectionPlane} {u : ProjectionPlane} {z : ℝ} (hf : HasDerivAt f u z) :
      HasDerivAt (fun t => (f t).1) u.1 z ∧ HasDerivAt (fun t => (f t).2) u.2 z :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hf,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hf⟩
  obtain ⟨u,v,hu,hv,hpos,hzero⟩ := D.arc.long_projected_sign D.cone
    ⟨_,D.shifted_mem hS⟩ ⟨_,D.shifted_mem hT⟩ (D.visits _ hS) (D.visits _ hT) ha
    (D.edgeTangent i) (D.edgeTangent k) (coord hdi).1 (coord hdi).2 (coord hdk).1 (coord hdk).2
  refine ⟨u,v,hu,hv,?_,?_⟩
  · rw [D.edgeTangent_det hj] at hpos
    exact hpos.trans (mul_pos_iff_of_pos_left D.edgeTangent_scale_pos)
  · rw [D.edgeTangent_det hj] at hzero
    exact hzero.trans (mul_eq_zero_iff_left D.edgeTangent_scale_pos.ne')

/-- Both Boolean crossing fields used by `DiagramData` survive the cut:
the over/under direction and the sign of height times tangent determinant. -/
theorem crossing_writhe (hj : N j ≠ 0) (i k : I) {s t : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hS : P.edgeTime a i s ∈ P.projectedVisitSet a N)
    (hT : P.edgeTime a k t ∈ P.projectedVisitSet a N)
    (he : axialProject N j (edgePoint (P.point i) (P.point (P.next i)) s) =
      axialProject N j (edgePoint (P.point k) (P.point (P.next k)) t))
    (hd : AxialCross.determinant N (P.point i) (P.point (P.next i))
      (P.point k) (P.point (P.next k)) ≠ 0) :
    ∃ u v : ProjectionPlane,
      HasDerivAt (fun z => pullProjection (D.arc.long D.coneBound z)) u (D.visit _ hS) ∧
      HasDerivAt (fun z => pullProjection (D.arc.long D.coneBound z)) v (D.visit _ hT) ∧
      (0 < D.arc.long D.coneBound (D.visit _ hS) 2-D.arc.long D.coneBound (D.visit _ hT) 2 ↔
        0 < AxialCross.height N (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k))) ∧
      (0 < (D.arc.long D.coneBound (D.visit _ hS) 2-D.arc.long D.coneBound (D.visit _ hT) 2) *
        pullPlaneDet u v ↔
        0 < AxialCross.height N (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k)) *
          AxialCross.determinant N (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k))) := by
  obtain ⟨u,v,hu,hv,hpos,hzero⟩ := D.crossing_tangent_sign hj i k hs ht hS hT he
  have hpair : axialProject N j (P.periodicParam a (P.edgeTime a i s)) =
      axialProject N j (P.periodicParam a (P.edgeTime a k t)) := by
    rw [P.periodicParam_edge a i ⟨s,Ioo_subset_Icc_self hs⟩,
      P.periodicParam_edge a k ⟨t,Ioo_subset_Icc_self ht⟩,lineMap_eq_edgePoint,lineMap_eq_edgePoint]
    exact he
  have hheight : P.periodicParam a (P.edgeTime a i s) j/N j -
      P.periodicParam a (P.edgeTime a k t) j/N j =
      AxialCross.height N (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k)) := by
    rw [P.periodicParam_edge a i ⟨s,Ioo_subset_Icc_self hs⟩,
      P.periodicParam_edge a k ⟨t,Ioo_subset_Icc_self ht⟩,lineMap_eq_edgePoint,lineMap_eq_edgePoint]
    obtain ⟨hs',ht'⟩ := (AxialCross.projected_intersection_iff N _ _ _ _ j hj hd s t).mp he
    dsimp only
    rw [hs',ht']
    simpa only [axialLongLinear_height] using axialLongLinear_crossing_height hj
      (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k)) hd
  have hp := D.visit_heights hj hT hS hpair.symm
  have hn := D.visit_heights hj hS hT hpair
  have hp' : 0 < D.arc.long D.coneBound (D.visit _ hS) 2-D.arc.long D.coneBound (D.visit _ hT) 2 ↔
      0 < AxialCross.height N (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k)) := by
    rw [← hheight,sub_pos,sub_pos]
    exact hp
  have hn' : D.arc.long D.coneBound (D.visit _ hS) 2-D.arc.long D.coneBound (D.visit _ hT) 2 < 0 ↔
      AxialCross.height N (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k)) < 0 := by
    rw [← hheight,sub_neg,sub_neg]
    exact hn
  have hnz : pullPlaneDet u v ≠ 0 := fun h => hd (hzero.mp h)
  have hneg : pullPlaneDet u v < 0 ↔
      AxialCross.determinant N (P.point i) (P.point (P.next i)) (P.point k) (P.point (P.next k)) < 0 := by
    constructor
    · intro h
      exact lt_of_le_of_ne (not_lt.mp (fun h' => (not_lt_of_gt h) (hpos.mpr h'))) hd
    · intro h
      exact lt_of_le_of_ne (not_lt.mp (fun h' => (not_lt_of_gt h) (hpos.mp h'))) hnz
  refine ⟨u,v,hu,hv,hp',?_⟩
  simp only [mul_pos_iff,hp',hn',hpos,hneg]

end PolygonLongCut
end
end KnotRemanence
