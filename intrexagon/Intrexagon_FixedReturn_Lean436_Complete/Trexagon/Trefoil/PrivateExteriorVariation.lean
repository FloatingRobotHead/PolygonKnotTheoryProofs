import TrexagonCompat
import Trefoil.PrivateExteriorEdges
import NondevelopableGapIncidence

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing GraphMetric IntervalPartition
open scoped Topology NNReal
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)
abbrev OutsideEdge := SimultaneousBoxes.ExteriorIndex P.index

noncomputable def cutExterior (i : Fin P.index.m) (z : Marks) (k : P.OutsideEdge) (s : Time) :=
  Sum.elim (fun k => sourceEdge K (P.cutSourceGap z k) s)
    (fun k => lineEdge (P.cutReturnStart i z k) (P.cutReturnEnd i z k) s) k

theorem cutExterior_wall (i : Fin P.index.m) (k : P.OutsideEdge) (s : Time) :
    P.cutExterior i (P.wallMarks i) k s=P.boxes.baseExterior P.index k s := by
  cases k with
  | inl k => simp only [cutExterior,Sum.elim_inl,P.cutSourceGap_wall]; rfl
  | inr k =>
    simp only [cutExterior,Sum.elim_inr,P.returnStart_base,P.returnEnd_base,←F.chordPiece_as_lineEdge]
    rfl

theorem cutExterior_variation (i : Fin P.index.m) {ε : ℝ≥0} (ep : 0<ε) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∀ k : P.OutsideEdge,
      (∀ s, ‖P.cutExterior i z k s-P.boxes.baseExterior P.index k s‖≤(ε:ℝ)) ∧
      LipschitzWith ε (fun s => P.cutExterior i z k s-P.boxes.baseExterior P.index k s) := by
  apply eventually_all.mpr
  intro k
  let f (z : Marks) (s : ℝ) := Sum.elim (fun k => sourceEdge K (P.cutSourceGap z k) s)
    (fun k => lineEdge (P.cutReturnStart i z k) (P.cutReturnEnd i z k) s) k
  have near : ∀ᶠ z in 𝓝 (P.wallMarks i),
      (∀ s ∈ Icc (0:ℝ) 1, dist (f z s) (f (P.wallMarks i) s)<ε) ∧
      LipschitzOnWith ε (fun s => f z s-f (P.wallMarks i) s) (Icc (0:ℝ) 1) := by
    cases k with
    | inl k => exact ((P.cutSourceGap_continuous k).tendsto _).eventually (sourceEdge_variation K _ ep)
    | inr k =>
      apply c1_edge_variation _ (fun z _ => P.cutReturnEnd i z k-P.cutReturnStart i z k) _ _ _ _ ep
      · have cp := (P.cutReturnStart_continuous i k).comp (continuous_fst : Continuous (Prod.fst : Marks×ℝ → Marks))
        have cq := (P.cutReturnEnd_continuous i k).comp (continuous_fst : Continuous (Prod.fst : Marks×ℝ → Marks))
        exact cp.add (continuous_snd.smul (cq.sub cp))
      · exact ((P.cutReturnEnd_continuous i k).sub (P.cutReturnStart_continuous i k)).comp continuous_fst
      · intro z s
        simpa only [one_smul,id_eq] using!
          ((hasDerivAt_id s).smul_const (P.cutReturnEnd i z k-P.cutReturnStart i z k)).const_add (P.cutReturnStart i z k)
  filter_upwards [near] with z hz
  simp_rw [←P.cutExterior_wall i]
  refine ⟨fun s => ?_,LipschitzWith.of_dist_le_mul (fun s t => hz.2.dist_le_mul (x:=s.val) s.property (y:=t.val) t.property)⟩
  simpa only [←dist_eq_norm] using! (hz.1 s s.property).le

theorem cutExterior_coincidences (i : Fin P.index.m) (ab : a<t) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∀ k l (s u : Time),
      P.boxes.baseExterior P.index k s=P.boxes.baseExterior P.index l u →
        P.cutExterior i z k s=P.cutExterior i z l u := by
  filter_upwards [P.privateExterior_transport i ab (η:=1) zero_lt_one] with z hw
  obtain ⟨H,_,_,_,_,src,ret⟩ := hw
  have atEdge (k : P.OutsideEdge) (s : Time) :
      H 1 (P.boxes.baseExterior P.index k s)=P.cutExterior i z k s := by
    cases k with
    | inl k => exact src k s
    | inr k => exact ret k s
  intro k l s u eq
  rw [←atEdge,←atEdge,eq]

noncomputable def endBit (i j : Fin P.index.m) (high : Bool) : Bool :=
  P.rightOfCut i (if high then j.succ else j.castSucc)

theorem cutExterior_boundary (i : Fin P.index.m) (ab : a<t) (z : Marks)
    (k : P.OutsideEdge) (s : Time) (j : Fin P.index.m)
    (hit : P.boxes.baseExterior P.index k s∈F.solidBox D[j]) :
    ∃ b : Bool, let v : Time := if b then 1 else 0
      (P.boxes.baseExterior P.index k s=D[j].model.box (v.val,D[j].model.first v) ∧
       P.cutExterior i z k s=D[j].model.box (v.val,D[j].model.first v)) ∨
      (P.boxes.baseExterior P.index k s=D[j].model.box (v.val,0) ∧
       P.cutExterior i z k s=P.privateFacePoint i j (P.endBit i j b) v z) := by
  have face := P.boxes.baseExterior_faceMetric P.index ab P.short P.lower P.upper.le
  obtain ⟨C,_,control⟩ := face
  have endpoint : s=0 ∨ s=1 := by
    rcases control k (P.index.returned j) s ⟨_,hit⟩ with ⟨e,ends,_,bound⟩|bound
    · simp only [dist_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at bound
      exact (Subtype.ext bound : s=e) ▸ ends
    · simp only [dist_self,mul_zero] at bound
      linarith
  let E := P.index
  let B := P.boxes
  let site := P.index.returned j
  obtain ⟨sorder,sinside,_⟩ := B.source_interval_properties E ab
  obtain ⟨slo,sw,shi,ss⟩ := B.source_holes E ab
  obtain ⟨rlo,rw,rhi,rr⟩ := B.return_holes E
  cases k with
  | inl k =>
    let h := E.source.symm site
    have left : B.sourceLeft E h=D[j].model.source 0 := by
      exact congrArg (fun v => (P.boxes.data v).model.source 0) (E.source.apply_symm_apply site)
    have right : B.sourceRight E h=D[j].model.source 1 := by
      exact congrArg (fun v => (P.boxes.data v).model.source 1) (E.source.apply_symm_apply site)
    rcases endpoint with rfl|rfl
    · have p : K.curve (B.sourceIntervals E 0 k).1∈F.solidBox D[j] := by
        simpa [SimultaneousBoxes.baseExterior,exteriorPiece,sourceEdge] using! hit
      have hp := B.source_parameter_of_solid P.short site
        ⟨P.lower.trans (sinside k).1,((sorder k).le.trans (sinside k).2).trans P.upper.le⟩ p
      have inc : gapStart a (B.sourceRight E) k∈Icc (B.sourceLeft E h) (B.sourceRight E h) := by
        rw [left,right]; exact hp
      obtain rfl := gapStart_hole_incidence _ _ slo sw ss k h inc
      refine ⟨true,Or.inl ⟨?_,?_⟩⟩ <;>
        simpa [cutExterior,cutSourceGap,SimultaneousBoxes.baseExterior,exteriorPiece,sourceEdge,
          SimultaneousBoxes.sourceIntervals,right,E,B] using (D[j].model.source_eq 1).symm
    · have p : K.curve (B.sourceIntervals E 0 k).2∈F.solidBox D[j] := by
        simpa [SimultaneousBoxes.baseExterior,exteriorPiece,sourceEdge] using! hit
      have hp := B.source_parameter_of_solid P.short site
        ⟨P.lower.trans ((sinside k).1.trans (sorder k).le),(sinside k).2.trans P.upper.le⟩ p
      have inc : gapEnd t (B.sourceLeft E) k∈Icc (B.sourceLeft E h) (B.sourceRight E h) := by
        rw [left,right]; simpa only [SimultaneousBoxes.sourceIntervals,add_zero] using! hp
      obtain rfl := gapEnd_hole_incidence _ _ shi sw ss k h inc
      refine ⟨false,Or.inl ⟨?_,?_⟩⟩ <;>
        simpa [cutExterior,cutSourceGap,SimultaneousBoxes.baseExterior,exteriorPiece,sourceEdge,
          SimultaneousBoxes.sourceIntervals,left,E,B] using (D[j].model.source_eq 0).symm
  | inr k =>
    have param {q : ℝ} (p : GraphMetric.returnEdge K (a,t) q∈F.solidBox D[j]) :
        q∈Icc (B.returnLeft E j) (B.returnRight E j) := by
      apply F.toRulingFrame.comparison_return_parameter (B.shear site) (F.x (P.site j)) D[j].radius
        (D[j].scale*F.speed (P.site j)) (D[j].scale*F.endSpeed) D[j].radius_pos
        (mul_ne_zero D[j].scale_pos.ne' (F.nonzero _ site.property)) (mul_ne_zero D[j].scale_pos.ne' F.endNonzero)
      change GraphMetric.returnEdge K (a,t) q∈F.solidBox (B.data site) at p
      simpa only [B.solid_coordinates,SimultaneousBoxes.comparisonCoordinates] using! p
    rcases endpoint with rfl|rfl
    · have inc : gapStart 0 (B.returnRight E) k∈Icc (B.returnLeft E j) (B.returnRight E j) :=
        param (by simpa [SimultaneousBoxes.baseExterior,exteriorPiece,chordPiece] using! hit)
      obtain rfl := gapStart_hole_incidence _ _ rlo rw rr k j inc
      refine ⟨true,Or.inr ⟨?_,?_⟩⟩
      · have h := (D[j].base_return_eq (1:Time)).symm
        norm_num [ChartedResolution.baseFraction] at h
        simpa [SimultaneousBoxes.baseExterior,exteriorPiece,chordPiece,SimultaneousBoxes.returnIntervals,
          SimultaneousBoxes.returnRight,returnEdge_eq] using h
      · simp [cutExterior,lineEdge,cutReturnStart,endBit]
    · have inc : gapEnd 1 (B.returnLeft E) k∈Icc (B.returnLeft E j) (B.returnRight E j) :=
        param (by simpa [SimultaneousBoxes.baseExterior,exteriorPiece,chordPiece] using! hit)
      obtain rfl := gapEnd_hole_incidence _ _ rhi rw rr k j inc
      refine ⟨false,Or.inr ⟨?_,?_⟩⟩
      · have h := (D[j].base_return_eq (0:Time)).symm
        norm_num [ChartedResolution.baseFraction] at h
        simpa [SimultaneousBoxes.baseExterior,exteriorPiece,chordPiece,SimultaneousBoxes.returnIntervals,
          SimultaneousBoxes.returnLeft,returnEdge_eq,sub_eq_add_neg] using h
      · simp [cutExterior,lineEdge,cutReturnEnd,endBit,j.isLt]

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
