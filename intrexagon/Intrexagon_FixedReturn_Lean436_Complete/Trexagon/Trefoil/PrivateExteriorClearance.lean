import TrexagonCompat
import Trefoil.PrivateReturnPartition

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing Tangle GraphMetric IntervalPartition
open scoped Topology
open private sourceEdge_range from NondevelopableUniformTrace
open private source_parameter_of_open from NondevelopableUniformOutside
open private station_edge chart_at_fraction from Trefoil.PrivateChordSections
open private chord_coord from NondevelopableComparisonSpatial
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}
variable {i : Fin P.index.m} {z : Marks} {m : P.RoomMargin} {C : P.CapData i z}
variable {O : P.CapObserver i} {guard : Guard m} {U : guard.Inner i}
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

private theorem station_source_mono (i : Fin P.index.m) :
    StrictMonoOn (fun s => (D[i].model.box.symm (K.curve s)).1)
      (ball (P.site i) (P.boxes.tolerance (P.index.returned i))) := by
  intro s hs t ht lt
  have m := D[i].longitudinal_mono hs ht lt
  change (D[i].model.box.symm (K.curve s)).1<(D[i].model.box.symm (K.curve t)).1
  simp only [D[i].chart,Homeomorph.symm_symm,RulingFrame.comparisonChart_apply]
  exact div_lt_div_of_pos_right (add_lt_add_left (div_lt_div_of_pos_right (sub_lt_sub_right m _) D[i].radius_pos) _) (by norm_num)

private theorem station_source (j : Fin P.index.m) (v : Time) :
    (D[j].model.box.symm (K.curve (D[j].model.source v))).1=v.val := by
  rw [←D[j].model.source_eq,D[j].model.box.symm_apply_apply]

private theorem source_window (O : P.CapObserver i) (v : Time) :
    D[i].model.source v∈ball (P.site i) O.radius := by
  have data := P.boxes.exhaustive (P.index.returned i)
  apply O.localizes _ (Ioo_subset_Icc_self (data.2.2.2.1 v)) (data.2.2.2.2.2.1 ?_)
  exact ⟨(v.val,D[i].model.first v),⟨v.property,mem_closedBall_zero_iff.mpr (D[i].model.source_inside v).le⟩,D[i].model.source_eq v⟩

private theorem chord_station_mono (ord : P.ChordOrder i z) (j : Fin P.index.m) (b : Bool) :
    StrictMono (fun u => (D[j].model.box.symm (P.chordAtCoord i b z u)).1) := by
  intro s t lt
  change (D[j].model.box.symm (P.chordAtCoord i b z s)).1<(D[j].model.box.symm (P.chordAtCoord i b z t)).1
  dsimp only [chordAtCoord]
  rw [station_edge,station_edge]
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_right _ (ord.positive j b)
  exact div_lt_div_of_pos_right (sub_lt_sub_right lt _) (P.spanWidth_pos i b)

private theorem chord_station_at (ord : P.ChordOrder i z) (j : Fin P.index.m) (b : Bool) (s : Time) :
    (D[j].model.box.symm (P.chordAtCoord i b z (P.levelOnChord i j b z s))).1=s.val := by
  rw [P.coord_level_point]; exact chart_at_fraction D[j] _ (ord.positive j b).ne' s

private theorem height_on_chord (O : P.CapObserver i) (b : Bool)
    (down : O.height (cutEnds (K:=K) b z).2<O.height (cutEnds (K:=K) b z).1) :
    StrictAnti (fun u => O.height (P.chordAtCoord i b z u)) := by
  intro s t h
  let e := cutEnds (K:=K) b z
  have lt : P.coordFrac i b s<P.coordFrac i b t :=
    div_lt_div_of_pos_right (sub_lt_sub_right h _) (P.spanWidth_pos i b)
  simp only [chordAtCoord,edge,map_add,map_smul,smul_eq_mul]
  change (1-P.coordFrac i b t)*O.height e.1+P.coordFrac i b t*O.height e.2 <
    (1-P.coordFrac i b s)*O.height e.1+P.coordFrac i b s*O.height e.2
  nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr down)]

private theorem source_on_exterior {A : PreparedPrivate i z m} (T : GuardedComparison A C O guard U)
    (win : Icc z.1.1 z.2.2⊆Icc P.L P.U) {v : ℝ} (hv : v∈Icc z.1.1 z.2.2)
    (miss : v∉Ioo (D[i].model.source 0) (D[i].model.source 1)) : T.adjust (K.curve v)=K.curve v := by
  by_cases inU : K.curve v∈U.room
  · have short := U.localSource v (win hv) inU
    have near := O.localizes v (win hv) (U.sourceRoom inU)
    have model (s : Time) : D[i].model.source s∈ball (P.site i) (P.boxes.tolerance (P.index.returned i)) := by
      simpa only [mem_ball,Real.dist_eq] using! D[i].model.source_near s
    have strict : C.left.val<C.right.val := C.order.2.1
    have l0 := C.left.property.1
    have r1 := C.right.property.2
    apply T.fixed
    intro b
    rcases le_or_gt v (D[i].model.source 0) with low|low
    · have station := (station_source_mono (P:=P) i).monotoneOn short (model 0) low
      rw [station_source] at station
      cases b
      · right
        have height := O.source.monotoneOn near (source_window O 0) low
        intro h
        exact (not_lt_of_ge height) (by simpa only [CapData.orientedHeight,CapData.sourceLeg,C.level_zero,
          endTime,Bool.false_eq_true,if_false,ContinuousMap.coe_mk] using! h.1)
      · left
        rintro ⟨_,half⟩
        change (C.left.val+C.right.val)/2<(D[i].model.box.symm (K.curve v)).1 at half
        change (D[i].model.box.symm (K.curve v)).1≤0 at station
        linarith
    · have high : D[i].model.source 1≤v := le_of_not_gt (fun x => miss ⟨low,x⟩)
      have station := (station_source_mono (P:=P) i).monotoneOn (model 1) short high
      rw [station_source] at station
      cases b
      · left
        rintro ⟨_,half⟩
        change (D[i].model.box.symm (K.curve v)).1<(C.left.val+C.right.val)/2 at half
        change 1≤(D[i].model.box.symm (K.curve v)).1 at station
        linarith
      · right
        have height := O.source.monotoneOn (source_window O 1) near high
        intro h
        exact (not_lt_of_ge (neg_le_neg height)) (by simpa only [CapData.orientedHeight,CapData.sourceLeg,C.level_zero,
          endTime,if_true,ContinuousMap.coe_mk,ContinuousLinearMap.neg_apply] using! h.1)
  · exact T.off _ inU

private theorem return_on_exterior {A : PreparedPrivate i z m} (T : GuardedComparison A C O guard U)
    (ord : P.ChordOrder i z) (b : Bool) (x : ℝ)
    (down : O.height (cutEnds (K:=K) b z).2<O.height (cutEnds (K:=K) b z).1)
    (side : if b then P.levelOnChord i i b z 1≤x else x≤P.levelOnChord i i b z 0) :
    T.adjust (P.chordAtCoord i b z x)=P.chordAtCoord i b z x := by
  have stations := chord_station_mono ord i b
  have heights := height_on_chord O b down
  have strict : C.left.val<C.right.val := C.order.2.1
  have l0 := C.left.property.1
  have r1 := C.right.property.2
  apply T.fixed
  intro a
  cases b
  · have ss := stations.monotone (show x≤P.levelOnChord i i false z 0 from side)
    rw [chord_station_at ord] at ss
    change _≤(0:ℝ) at ss
    cases a
    · right
      have hh := heights.antitone (show x≤P.levelOnChord i i false z 0 from side)
      intro bad
      apply (not_lt_of_ge hh)
      have b := bad.2
      change O.height (P.chordAtCoord i false z x)<O.height (C.returnLeg false 0) at b
      simpa only [CapData.returnLeg,ContinuousMap.coe_mk,C.level_zero,endTime,P.coord_level_point] using! b
    · left; rintro ⟨_,half⟩
      change (C.left.val+C.right.val)/2<_ at half
      linarith
  · have ss := stations.monotone (show P.levelOnChord i i true z 1≤x from side)
    rw [chord_station_at ord] at ss
    change (1:ℝ)≤_ at ss
    cases a
    · left; rintro ⟨_,half⟩
      change _<(C.left.val+C.right.val)/2 at half
      linarith
    · right
      have hh := heights.antitone (show P.levelOnChord i i true z 1≤x from side)
      intro bad
      apply (not_lt_of_ge (neg_le_neg hh))
      have b := bad.2
      simpa only [CapData.orientedHeight,if_true,ContinuousLinearMap.neg_apply,CapData.returnLeg,ContinuousMap.coe_mk,
        C.level_zero,endTime,P.coord_level_point] using! b

theorem exterior_fixed {A : PreparedPrivate i z m} (T : GuardedComparison A C O guard U)
    (ab : a<t) (src : P.SourceOrder z) (ord : P.ChordOrder i z)
    (win : Icc z.1.1 z.2.2⊆Icc P.L P.U) (down : ∀ b, O.height (cutEnds (K:=K) b z).2<O.height (cutEnds (K:=K) b z).1)
    (face : ∀ j b v, P.privateFacePoint i j b v z=
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v))
    (k : P.OutsideEdge) (s : Time) :
    let x := P.cutExterior i z k s
    A.motion.map 1 x=x ∧ T.adjust x=x := by
  let E := P.index
  let B := P.boxes
  let x := P.cutExterior i z k s
  cases k with
  | inl k =>
    have data := B.source_holes E ab
    have ad := A.cut.order.1.trans (A.cut.order.2.1.trans A.cut.order.2.2.1)
    have g := gap_bounds _ _ ad src.low data.2.1 src.high data.2.2.2 k
    let v := (P.cutSourceGap z k).1+(s:ℝ)*((P.cutSourceGap z k).2-(P.cutSourceGap z k).1)
    have same : P.cutExterior i z (.inl k) s=K.curve v := rfl
    have within : v∈Icc (P.cutSourceGap z k).1 (P.cutSourceGap z k).2 := by
      change _+_ * _∈Icc _ _
      have span : 0≤(P.cutSourceGap z k).2-(P.cutSourceGap z k).1 := sub_nonneg.mpr g.2.1.le
      exact ⟨le_add_of_nonneg_right (mul_nonneg s.property.1 span),
        by have h := mul_le_mul_of_nonneg_right s.property.2 span; linarith only [h]⟩
    have vx : v∈Icc z.1.1 z.2.2 := ⟨g.1.trans within.1,within.2.trans g.2.2⟩
    have miss (j : Site (K:=K) (a:=a) (d:=t)) : v∉Ioo ((B.data j).model.source 0) ((B.data j).model.source 1) := by
      let h := E.source.symm j
      have l : B.sourceLeft E h=(B.data j).model.source 0 :=
        congrArg (fun j => (B.data j).model.source 0) (E.source.apply_symm_apply j)
      have r : B.sourceRight E h=(B.data j).model.source 1 :=
        congrArg (fun j => (B.data j).model.source 1) (E.source.apply_symm_apply j)
      rw [←l,←r]
      exact gap_misses_hole _ _ data.2.1 data.2.2.2 k h within
    rw [same]
    exact ⟨A.motion.fixed 1 _ (fun j _ hit => miss j (source_parameter_of_open B P.short j (win vx) hit)),
      source_on_exterior T win vx (miss (E.returned i))⟩
  | inr k =>
    let b := gapSide i k
    let l (j : Fin P.index.m) := P.levelOnChord i j b z 0
    let r (j : Fin P.index.m) := P.levelOnChord i j b z 1
    obtain ⟨u,hu,eq⟩ : P.cutExterior i z (.inr k) s∈P.chordAtCoord i b z ''
        Icc (gapStart 0 r k) (gapEnd 1 l k) := (P.cutReturnGap_image i z ord face k).symm ▸ mem_range_self s
    rw [←eq]
    constructor
    · apply A.motion.fixed
      intro j _ hit
      let h := E.returned.symm j
      have site : E.returned h=j := E.returned.apply_symm_apply _
      have loc : (D[h].model.box.symm (P.chordAtCoord i b z u)).1∈Ioo 0 1 := by
        obtain ⟨v,hv,eq⟩ := hit
        rw [←eq]
        change ((B.data (E.returned h)).model.box.symm ((B.data j).model.box v)).1∈Ioo 0 1
        rw [site,Homeomorph.symm_apply_apply]
        exact hv.1
      have mono := chord_station_mono ord h b
      have bad := gap_misses_hole l r (ord.width b) (ord.ordered b) k h hu
      apply bad
      constructor
      · apply mono.lt_iff_lt.mp
        rw [chord_station_at ord]; exact loc.1
      · apply mono.lt_iff_lt.mp
        rw [chord_station_at ord]; exact loc.2
    · apply return_on_exterior T ord b u (down b)
      have bounds := gap_position (a:=(0:ℝ)) (d:=1) l r (ord.width b) (ord.ordered b) i k
      cases choice : b
      · simpa only [l,choice,Bool.false_eq_true,if_false] using! hu.2.trans (bounds.1 choice)
      · simpa only [r,choice,if_true] using! (bounds.2 choice).trans hu.1

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
