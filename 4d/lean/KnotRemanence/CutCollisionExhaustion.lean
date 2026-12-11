module
public import KnotRemanence.PolygonLongCutData
@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section
namespace PolygonLongCut
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  {P : CyclicPolygon I Point3} {a : I} {N : Point3} {j : Fin 3}
  (D : PolygonLongCut P a N j)

def originalTime (x : ℝ) : ℝ := cutWrap D.cut (longCutClock D.arc.radius x)

theorem cut_interior : D.cut ∈ Ioo (0:ℝ) 1 := by
  refine ⟨D.cut_mem.1,D.cut_mem.2.trans_le ?_⟩
  apply (inv_le_one₀ P.card_pos_real).mpr
  exact_mod_cast (show 1 ≤ Fintype.card I by have := P.at_least_three; omega)

theorem originalTime_mem (x : ℝ) : D.originalTime x ∈ Ico (0:ℝ) 1 :=
  cutWrap_mem D.cut_interior (longCutClock_mem D.arc.radius_gt x)

theorem originalTime_injective : Function.Injective D.originalTime := by
  intro x y h
  exact (longCutClock_strictMono D.arc.radius_gt).injective
    (cutWrap_injectiveOn (longCutClock_mem D.arc.radius_gt x) (longCutClock_mem D.arc.radius_gt y) h)

theorem originalTime_visit {s : ℝ} (hs : s ∈ P.projectedVisitSet a N) :
    D.originalTime (D.visit s hs) = s := by
  unfold originalTime visit
  rw [longCutParameters_clock]
  change cutWrap D.cut (s-D.cut) = s
  unfold cutWrap
  rw [add_sub_cancel]
  exact if_neg (not_le.mpr (P.projectedVisitSet_interior a N s hs).2)

theorem long_projection_iff (hj : N j ≠ 0) (x y : ℝ) :
    pullProjection (D.arc.long D.coneBound x) = pullProjection (D.arc.long D.coneBound y) ↔
    axialProject N j (P.periodicParam a (D.originalTime x)) =
      axialProject N j (P.periodicParam a (D.originalTime y)) := by
  have hp (u : ℝ) : P.axialParam a N j (D.originalTime u) =
      P.axialParam a N j (D.cut + longCutClock D.arc.radius u) :=
    cutWrap_periodic (fun t => congrArg (axialLongLinear N j) (P.periodicParam_periodic a t)) _ _
  unfold FlatCutCurve.long
  rw [cutInversion_same_projected_pairs _ (D.cone _ (longCutClock_mem D.arc.radius_gt x))
    (D.cone _ (longCutClock_mem D.arc.radius_gt y)),D.source,D.source,← hp x,← hp y]
  have hsub (p q w : PullSpace) : pullProjection (p-w) = pullProjection (q-w) ↔
      pullProjection p = pullProjection q := by
    change (p 0-w 0,p 1-w 1) = (q 0-w 0,q 1-w 1) ↔ (p 0,p 1) = (q 0,q 1)
    simp only [Prod.mk.injEq,sub_left_inj]
  rw [hsub,cutFrame_same_fibers]
  exact axialLongLinear_same_fibers hj _ _


theorem long_collision_visits (hj : N j ≠ 0) (g : P.RegularAxialProjection N j)
    {x y : ℝ} (hne : x ≠ y)
    (he : pullProjection (D.arc.long D.coneBound x) = pullProjection (D.arc.long D.coneBound y)) :
    ∃ (s t : ℝ) (hs : s ∈ P.projectedVisitSet a N) (ht : t ∈ P.projectedVisitSet a N),
      D.visit s hs = x ∧ D.visit t ht = y := by
  have hp := (D.long_projection_iff hj x y).mp he
  have hd := D.originalTime_injective.ne hne
  have hs := P.projectedVisitSet_complete a j g hj (D.originalTime_mem x) (D.originalTime_mem y) hd hp
  have ht := P.projectedVisitSet_complete a j g hj (D.originalTime_mem y) (D.originalTime_mem x) hd.symm hp.symm
  exact ⟨_,_,hs,ht,D.originalTime_injective (D.originalTime_visit hs),
    D.originalTime_injective (D.originalTime_visit ht)⟩
end PolygonLongCut
end
end KnotRemanence
