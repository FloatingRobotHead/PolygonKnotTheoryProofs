import TrexagonCompat
import NondevelopableUniformGeometry
import NondevelopableGapIncidence

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Filter Metric GraphMetric CylinderGluing IntervalPartition OneHole.Extraction
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

theorem baseExterior_boundary_labels (ab : a<d) (short : U<L+1)
    (lower : L≤a) (upper : d≤U) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ (i : ExteriorIndex E) (e : Time), e=0 ∨ e=1 →
      ∀ j : WallData.Site (K:=K) (a:=a) (d:=d), B.baseExterior E i e∈F.solidBox (B.data j) →
        ∃ v : Time, (v=0 ∨ v=1) ∧
          ((B.baseExterior E i e=(B.data j).model.box (v.val,(B.data j).model.first v) ∧
            B.movingExterior E h i e=(B.data j).model.box (v.val,(B.data j).model.first v)) ∨
           (B.baseExterior E i e=(B.data j).model.box (v.val,0) ∧
            B.movingExterior E h i e=(B.data j).model.box (v.val,B.faceScreen j h v))) := by
  obtain ⟨sourceOrder,sourceInside,sourceApart⟩ := B.source_interval_properties E ab
  obtain ⟨slo,sw,shi,sorder⟩ := B.source_holes E ab
  obtain ⟨rlo,rw,rhi,rorder⟩ := B.return_holes E
  filter_upwards [B.faceScreen_mark_eventually] with h marks
  intro i e endpoint j inside
  cases i with
  | inl i =>
    let k := E.source.symm j
    have left_eq : B.sourceLeft E k=(B.data j).model.source 0 := by
      change (B.data (E.source k)).model.source 0=(B.data j).model.source 0
      rw [show E.source k=j from E.source.apply_symm_apply j]
    have right_eq : B.sourceRight E k=(B.data j).model.source 1 := by
      change (B.data (E.source k)).model.source 1=(B.data j).model.source 1
      rw [show E.source k=j from E.source.apply_symm_apply j]
    rcases endpoint with rfl|rfl
    · have point : K.curve (B.sourceIntervals E 0 i).1∈F.solidBox (B.data j) := by
        simpa [baseExterior,WallData.exteriorPiece,Sum.elim_inl,sourceEdge,
          zero_mul,add_zero] using inside
      have inRange : (B.sourceIntervals E 0 i).1∈Icc L U :=
        ⟨lower.trans (sourceInside i).1,((sourceOrder i).le.trans (sourceInside i).2).trans upper⟩
      have parameter := B.source_parameter_of_solid short j inRange point
      have member : gapStart a (B.sourceRight E) i∈Icc (B.sourceLeft E k) (B.sourceRight E k) := by
        rw [left_eq,right_eq]
        exact parameter
      have index := gapStart_hole_incidence (B.sourceLeft E) (B.sourceRight E) slo sw sorder i k member
      subst i
      refine ⟨1,Or.inr rfl,Or.inl ⟨?_,?_⟩⟩
      · simpa [baseExterior,WallData.exteriorPiece,sourceEdge,sourceIntervals,right_eq]
          using! ((B.data j).model.source_eq 1).symm
      · simpa [movingExterior,sourceEdge,sourceIntervals,right_eq]
          using! ((B.data j).model.source_eq 1).symm
    · have point : K.curve (B.sourceIntervals E 0 i).2∈F.solidBox (B.data j) := by
        simpa [baseExterior,WallData.exteriorPiece,Sum.elim_inl,sourceEdge,
          one_mul,add_sub_cancel_left] using inside
      have inRange : (B.sourceIntervals E 0 i).2∈Icc L U :=
        ⟨lower.trans ((sourceInside i).1.trans (sourceOrder i).le),(sourceInside i).2.trans upper⟩
      have parameter := B.source_parameter_of_solid short j inRange point
      have member : gapEnd d (B.sourceLeft E) i∈Icc (B.sourceLeft E k) (B.sourceRight E k) := by
        rw [left_eq,right_eq]
        simpa only [sourceIntervals,add_zero] using! parameter
      have index := gapEnd_hole_incidence (B.sourceLeft E) (B.sourceRight E) shi sw sorder i k member
      subst i
      refine ⟨0,Or.inl rfl,Or.inl ⟨?_,?_⟩⟩
      · simpa [baseExterior,WallData.exteriorPiece,sourceEdge,sourceIntervals,left_eq]
          using! ((B.data j).model.source_eq 0).symm
      · simpa [movingExterior,sourceEdge,sourceIntervals,left_eq]
          using! ((B.data j).model.source_eq 0).symm
  | inr i =>
    let k := E.returned.symm j
    have left_eq : B.returnLeft E k=F.x j.val-(B.data j).radius := by
      change F.x (E.returned k).val-(B.data (E.returned k)).radius=_
      rw [show E.returned k=j from E.returned.apply_symm_apply j]
    have right_eq : B.returnRight E k=F.x j.val+(B.data j).radius := by
      change F.x (E.returned k).val+(B.data (E.returned k)).radius=_
      rw [show E.returned k=j from E.returned.apply_symm_apply j]
    have param {q : ℝ} (hit : GraphMetric.returnEdge K (a,d) q∈F.solidBox (B.data j)) :
        q∈Icc (F.x j.val-(B.data j).radius) (F.x j.val+(B.data j).radius) := by
      apply F.toRulingFrame.comparison_return_parameter (B.shear j) (F.x j.val) (B.data j).radius
        ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed) (B.data j).radius_pos
        (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
        (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero)
      simpa only [B.solid_coordinates,comparisonCoordinates] using! hit
    rcases endpoint with rfl|rfl
    · have point : GraphMetric.returnEdge K (a,d) (B.returnIntervals E i).1∈F.solidBox (B.data j) := by
        simpa [baseExterior,WallData.exteriorPiece,Sum.elim_inr,WallData.chordPiece,
          zero_mul,add_zero] using inside
      have member : gapStart 0 (B.returnRight E) i∈Icc (B.returnLeft E k) (B.returnRight E k) := by
        rw [left_eq,right_eq]
        exact param point
      have index := gapStart_hole_incidence (B.returnLeft E) (B.returnRight E) rlo rw rorder i k member
      subst i
      refine ⟨1,Or.inr rfl,Or.inr ⟨?_,?_⟩⟩
      · have eq := ((B.data j).base_return_eq (1:Time)).symm
        norm_num [WallData.ChartedResolution.baseFraction] at eq
        simpa [baseExterior,WallData.exteriorPiece,WallData.chordPiece,returnIntervals,
          right_eq,GraphMetric.returnEdge_eq] using eq
      · simpa [movingExterior,movingReturnIntervals,lineEdge,k] using! (marks j 1).symm
    · have point : GraphMetric.returnEdge K (a,d) (B.returnIntervals E i).2∈F.solidBox (B.data j) := by
        simpa [baseExterior,WallData.exteriorPiece,Sum.elim_inr,WallData.chordPiece,
          one_mul,add_sub_cancel_left] using inside
      have member : gapEnd 1 (B.returnLeft E) i∈Icc (B.returnLeft E k) (B.returnRight E k) := by
        rw [left_eq,right_eq]
        exact param point
      have index := gapEnd_hole_incidence (B.returnLeft E) (B.returnRight E) rhi rw rorder i k member
      subst i
      refine ⟨0,Or.inl rfl,Or.inr ⟨?_,?_⟩⟩
      · have eq := ((B.data j).base_return_eq (0:Time)).symm
        norm_num [WallData.ChartedResolution.baseFraction] at eq
        simpa [baseExterior,WallData.exteriorPiece,WallData.chordPiece,returnIntervals,
          left_eq,GraphMetric.returnEdge_eq,sub_eq_add_neg] using eq
      · simpa [movingExterior,movingReturnIntervals,lineEdge,k] using! (marks j 0).symm

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes
