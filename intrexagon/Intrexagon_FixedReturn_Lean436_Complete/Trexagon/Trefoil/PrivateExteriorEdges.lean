import TrexagonCompat
import Trefoil.PrivateActiveCaps
import NondevelopableUniformCoincidences
import NondevelopableExteriorTransport

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing GraphMetric IntervalPartition
open scoped Topology
open private axis_coords screen_edge from Trefoil.PrivateActiveCaps
open private chart_at_fraction from Trefoil.PrivateChordSections
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

noncomputable def cutEnds (b : Bool) (z : Marks) : Space × Space :=
  if b then (K.curve z.2.1,K.curve z.2.2) else (K.curve z.1.1,K.curve z.1.2)

noncomputable def wallMarks (i : Fin P.index.m) : Marks := ((a,P.site i),(P.site i,t))

private noncomputable def gap (j : Fin P.index.m) (e : Space × Space) : ℝ :=
  (D[j].model.box.symm e.2).1-(D[j].model.box.symm e.1).1

private theorem ends_cont (b : Bool) : Continuous (cutEnds (K:=K) b) := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  cases b
  · exact (ck.comp continuous_fst.fst).prodMk (ck.comp continuous_fst.snd)
  · exact (ck.comp continuous_snd.fst).prodMk (ck.comp continuous_snd.snd)

private theorem gap_pos (i j : Fin P.index.m) (b : Bool) :
    0<P.gap j (cutEnds (K:=K) b (P.wallMarks i)) := by
  have A := axis_coords P j (s:=a) (w:=0) (by simp [edge])
  have T := axis_coords P j (s:=t) (w:=1) (by simp [edge])
  have I := axis_coords P j (F.hit _ (P.index.returned i).property)
  have x := F.frac (P.site i) (P.index.returned i).property
  change (D[j].model.box.symm (K.curve (P.site i))) = _ at I
  cases b
  · change 0 < (D[j].model.box.symm (K.curve (P.site i))).1 - (D[j].model.box.symm (K.curve a)).1
    rw [I,A]
    change 0 < (((F.x (P.site i)-F.x (P.site j))/D[j].radius+1)/2) - (((0-F.x (P.site j))/D[j].radius+1)/2)
    convert! div_pos (div_pos x.1 D[j].radius_pos) (by norm_num : (0:ℝ)<2) using 1; ring
  · change 0 < (D[j].model.box.symm (K.curve t)).1 - (D[j].model.box.symm (K.curve (P.site i))).1
    rw [T,I]
    have h := div_pos (sub_pos.mpr x.2) D[j].radius_pos
    change 0 < (((1-F.x (P.site j))/D[j].radius+1)/2) - (((F.x (P.site i)-F.x (P.site j))/D[j].radius+1)/2)
    linarith [show (1-F.x (P.site j))/D[j].radius-(F.x (P.site i)-F.x (P.site j))/D[j].radius =
      (1-F.x (P.site i))/D[j].radius by ring]

noncomputable def privateFacePoint (i j : Fin P.index.m) (b : Bool) (v : Time) (z : Marks) : Space :=
  let e := cutEnds (K:=K) b z
  edge e.1 e.2 (((v:ℝ)-(D[j].model.box.symm e.1).1) /
    max (P.gap j (cutEnds (K:=K) b (P.wallMarks i))/2) (P.gap j e))

theorem privateFacePoint_continuous (i j : Fin P.index.m) (b : Bool) (v : Time) :
    Continuous (P.privateFacePoint i j b v) := by
  have ce := ends_cont (K:=K) b
  have cg : Continuous (fun z => P.gap j (cutEnds (K:=K) b z)) :=
    ((D[j].model.box.symm.continuous.comp ce.snd).fst).sub
      ((D[j].model.box.symm.continuous.comp ce.fst).fst)
  have den (z : Marks) : max (P.gap j (cutEnds (K:=K) b (P.wallMarks i))/2)
      (P.gap j (cutEnds (K:=K) b z)) ≠ 0 :=
    (lt_of_lt_of_le (half_pos (P.gap_pos i j b)) (le_max_left ..)).ne'
  have frac := ((continuous_const (y:=(v:ℝ))).sub (D[j].model.box.symm.continuous.comp ce.fst).fst).div
    (continuous_const.max cg) den
  exact ((continuous_const.sub frac).smul ce.fst).add (frac.smul ce.snd)

theorem privateFacePoint_physical (i : Fin P.index.m) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∀ (j : Fin P.index.m) (b : Bool) (v : Time),
      P.privateFacePoint i j b v z =
        edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2
          (D[j].fractionAt (cutEnds (K:=K) b z) v) := by
  simp_rw [eventually_all (ι:=Fin P.index.m),eventually_all (ι:=Bool)]
  intro j b
  have ce := ends_cont (K:=K) b
  have cg : Continuous (fun z => P.gap j (cutEnds (K:=K) b z)) :=
    ((D[j].model.box.symm.continuous.comp ce.snd).fst).sub
      ((D[j].model.box.symm.continuous.comp ce.fst).fst)
  filter_upwards [(cg.tendsto (P.wallMarks i)).eventually_const_lt (half_lt_self (P.gap_pos i j b))]
    with z hz
  intro v
  dsimp only [privateFacePoint]
  rw [max_eq_right hz.le]
  rfl

theorem privateFacePoint_wall (i j : Fin P.index.m) (b : Bool) (v : Time) :
    P.privateFacePoint i j b v (P.wallMarks i)=D[j].model.box (v.val,0) := by
  let e := cutEnds (K:=K) b (P.wallMarks i)
  rw [(P.privateFacePoint_physical i).self_of_nhds j b v]
  apply D[j].model.box.symm.injective
  rw [Homeomorph.symm_apply_apply]
  refine Prod.ext (chart_at_fraction D[j] e (P.gap_pos i j b).ne' v) ?_
  rw [screen_edge P j]
  have A := axis_coords P j (s:=a) (w:=0) (by simp [edge])
  have T := axis_coords P j (s:=t) (w:=1) (by simp [edge])
  have I := axis_coords P j (F.hit _ (P.index.returned i).property)
  cases b <;> simp [cutEnds,wallMarks,A,T,I]

noncomputable def cutSourceGap (z : Marks) (k : Fin (P.index.n+1)) : ℝ × ℝ :=
  (gapStart z.1.1 (P.boxes.sourceRight P.index) k,
   gapEnd z.2.2 (P.boxes.sourceLeft P.index) k)

noncomputable def rightOfCut (i : Fin P.index.m) (k : Fin (P.index.m+1)) : Bool := decide (i.val<k.val)

noncomputable def cutReturnStart (i : Fin P.index.m) (z : Marks) (k : Fin (P.index.m+1)) : Space :=
  if h : 0<k.val then
    P.privateFacePoint i ⟨k.val-1,by omega⟩ (P.rightOfCut i k) 1 z
  else K.curve z.1.1

noncomputable def cutReturnEnd (i : Fin P.index.m) (z : Marks) (k : Fin (P.index.m+1)) : Space :=
  if h : k.val<P.index.m then
    P.privateFacePoint i ⟨k.val,h⟩ (P.rightOfCut i k) 0 z
  else K.curve z.2.2

theorem returnStart_base (i : Fin P.index.m) (k : Fin (P.index.m+1)) :
    P.cutReturnStart i (P.wallMarks i) k=
      edge (K.curve a) (K.curve t) (P.boxes.returnIntervals P.index k).1 := by
  unfold cutReturnStart SimultaneousBoxes.returnIntervals gapStart
  split <;> rename_i h
  · rw [P.privateFacePoint_wall,ChartedResolution.base_return_eq]
    norm_num [ChartedResolution.baseFraction,SimultaneousBoxes.returnRight]
  · simp [wallMarks,edge]

theorem returnEnd_base (i : Fin P.index.m) (k : Fin (P.index.m+1)) :
    P.cutReturnEnd i (P.wallMarks i) k=
      edge (K.curve a) (K.curve t) (P.boxes.returnIntervals P.index k).2 := by
  unfold cutReturnEnd SimultaneousBoxes.returnIntervals gapEnd
  split <;> rename_i h
  · rw [P.privateFacePoint_wall,ChartedResolution.base_return_eq]
    simp [ChartedResolution.baseFraction,SimultaneousBoxes.returnLeft,sub_eq_add_neg]
  · simp [wallMarks,edge]

theorem cutSourceGap_continuous (k : Fin (P.index.n+1)) :
    Continuous (fun z => P.cutSourceGap z k) := by
  apply Continuous.prodMk
  · unfold gapStart
    split <;> first | exact continuous_const | exact continuous_fst.fst
  · unfold gapEnd
    split <;> first | exact continuous_const | exact continuous_snd.snd

theorem cutReturnStart_continuous (i : Fin P.index.m) (k : Fin (P.index.m+1)) :
    Continuous (fun z => P.cutReturnStart i z k) := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  unfold cutReturnStart
  split <;> first | exact P.privateFacePoint_continuous .. | exact ck.comp continuous_fst.fst

theorem cutReturnEnd_continuous (i : Fin P.index.m) (k : Fin (P.index.m+1)) :
    Continuous (fun z => P.cutReturnEnd i z k) := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  unfold cutReturnEnd
  split <;> first | exact P.privateFacePoint_continuous .. | exact ck.comp continuous_snd.snd

theorem cutSourceGap_wall (i : Fin P.index.m) (k : Fin (P.index.n+1)) :
    P.cutSourceGap (P.wallMarks i) k=P.boxes.sourceIntervals P.index 0 k := by
  simp [cutSourceGap,wallMarks,SimultaneousBoxes.sourceIntervals]

theorem privateExterior_transport (i : Fin P.index.m) (ab : a<t) {η : ℝ} (pos : 0<η) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun p : Time×Space => H p.1 p.2) ∧
      Continuous (fun p : Time×Space => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ τ x, dist (H τ x) x<η) ∧
      (∀ k (s : Time), H 1 (sourceEdge K (P.boxes.sourceIntervals P.index 0 k) s)=
        sourceEdge K (P.cutSourceGap z k) s) ∧
      (∀ k (s : Time), H 1 (F.chordPiece (P.boxes.returnIntervals P.index k) s)=
        lineEdge (P.cutReturnStart i z k) (P.cutReturnEnd i z k) s) := by
  obtain ⟨so,si,sa⟩ := P.boxes.source_interval_properties P.index ab
  obtain ⟨ro,ri,ra⟩ := P.boxes.return_interval_properties P.index
  apply F.bounded_exterior_transport (P.wallMarks i) _ _ so si sa
    (P.boxes.source_intervals_remove_sites P.index) ro ri ra _ _ _
    P.cutSourceGap_continuous (P.cutReturnStart_continuous i) (P.cutReturnEnd_continuous i)
    (P.cutSourceGap_wall i) (P.returnStart_base i) (P.returnEnd_base i) _ pos
  · apply Eventually.of_forall
    intro z
    have sh := P.boxes.source_holes P.index ab
    have rh := P.boxes.return_holes P.index
    constructor
    · intro k j sk rj
      have sn : ¬0<k.val := by
        intro h
        have eq : P.boxes.sourceRight P.index ⟨k.val-1,by omega⟩=a := by
          simpa [SimultaneousBoxes.sourceIntervals,gapStart,h] using! sk
        exact ((sh.1 _).trans (sh.2.1 _)).ne eq.symm
      have rn : ¬0<j.val := by
        intro h
        have eq : P.boxes.returnRight P.index ⟨j.val-1,by omega⟩=0 := by
          simpa [SimultaneousBoxes.returnIntervals,gapStart,h] using! rj
        exact ((rh.1 _).trans (rh.2.1 _)).ne eq.symm
      simp [cutSourceGap,cutReturnStart,gapStart,sn,rn]
    · intro k j sk rj
      have sn : ¬k.val<P.index.n := by
        intro h
        have eq : P.boxes.sourceLeft P.index ⟨k.val,h⟩=t := by
          simpa [SimultaneousBoxes.sourceIntervals,gapEnd,h] using! sk
        exact ((sh.2.1 _).trans (sh.2.2.1 _)).ne eq
      have rn : ¬j.val<P.index.m := by
        intro h
        have eq : P.boxes.returnLeft P.index ⟨j.val,h⟩=1 := by
          simpa [SimultaneousBoxes.returnIntervals,gapEnd,h] using! rj
        exact ((rh.2.1 _).trans (rh.2.2.1 _)).ne eq
      simp [cutSourceGap,cutReturnEnd,gapEnd,sn,rn]

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
