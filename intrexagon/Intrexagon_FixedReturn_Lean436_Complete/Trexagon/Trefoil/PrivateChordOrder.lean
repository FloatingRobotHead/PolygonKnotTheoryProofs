import TrexagonCompat
import Trefoil.GuardedCappedComparison
import Trefoil.PrivateIntervalCover

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing GraphMetric IntervalPartition
open scoped Topology
open private gap gap_pos ends_cont from Trefoil.PrivateExteriorEdges
open private station_edge from Trefoil.PrivateChordSections
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

noncomputable def spanStart (i : Fin P.index.m) (b : Bool) : ℝ := if b then F.x (P.site i) else 0
noncomputable def spanWidth (i : Fin P.index.m) (b : Bool) : ℝ := if b then 1-F.x (P.site i) else F.x (P.site i)
noncomputable def chordCoord (i : Fin P.index.m) (b : Bool) (v : ℝ) :=
  P.spanStart i b+v*P.spanWidth i b
noncomputable def coordFrac (i : Fin P.index.m) (b : Bool) (v : ℝ) :=
  (v-P.spanStart i b)/P.spanWidth i b
noncomputable def levelOnChord (i j : Fin P.index.m) (b : Bool) (z : Marks) (v : Time) :=
  P.chordCoord i b (D[j].fractionAt (cutEnds (K:=K) b z) v)
noncomputable def chordAtCoord (i : Fin P.index.m) (b : Bool) (z : Marks) (c : ℝ) : Space :=
  let e := cutEnds (K:=K) b z
  edge e.1 e.2 (P.coordFrac i b c)

theorem spanWidth_pos (i : Fin P.index.m) (b : Bool) : 0<P.spanWidth i b := by
  have h := F.frac _ (P.index.returned i).property
  cases b
  · exact h.1
  · exact sub_pos.mpr h.2

@[simp] theorem frac_coord (i : Fin P.index.m) (b : Bool) (v : ℝ) :
    P.coordFrac i b (P.chordCoord i b v)=v := by
  unfold chordCoord coordFrac
  field_simp [(P.spanWidth_pos i b).ne'] <;> ring

@[simp] theorem coord_frac (i : Fin P.index.m) (b : Bool) (v : ℝ) :
    P.chordCoord i b (P.coordFrac i b v)=v := by
  unfold chordCoord coordFrac
  field_simp [(P.spanWidth_pos i b).ne'] <;> ring

theorem coord_strict (i : Fin P.index.m) (b : Bool) : StrictMono (P.chordCoord i b) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right h (P.spanWidth_pos i b)) _

theorem chord_at_wall (i : Fin P.index.m) (b : Bool) (v : ℝ) :
    let e := cutEnds (K:=K) b (P.wallMarks i)
    edge e.1 e.2 v=edge (K.curve a) (K.curve t) (P.chordCoord i b v) := by
  have hit : K.curve (P.site i)=edge (K.curve a) (K.curve t) (F.x (P.site i)) :=
    F.hit _ (P.index.returned i).property
  cases b <;> simp only [cutEnds,wallMarks,chordCoord,spanStart,spanWidth,Bool.false_eq_true,if_false,if_true,hit,edge] <;> module

theorem levelOnChord_wall (i j : Fin P.index.m) (b : Bool) (v : Time) :
    P.levelOnChord i j b (P.wallMarks i) v=D[j].baseFraction v := by
  have x : K.curve a≠K.curve t := by
    have h := (P.index.returned i).property.1
    exact fun eq => h.1.trans h.2 |>.ne (F.source_injOn ⟨le_rfl,(h.1.trans h.2).le⟩ ⟨(h.1.trans h.2).le,le_rfl⟩ eq)
  apply Tangle.chord_parameter_injective x
  rw [levelOnChord,←P.chord_at_wall i b,←(P.privateFacePoint_physical i).self_of_nhds j b v,
    P.privateFacePoint_wall,D[j].base_return_eq]

theorem levelOnChord_continuousAt (i j : Fin P.index.m) (b : Bool) (v : Time) :
    ContinuousAt (fun z => P.levelOnChord i j b z v) (P.wallMarks i) := by
  have ce := ends_cont (K:=K) b
  have low := (D[j].model.box.symm.continuous.comp ce.fst).fst
  have hi := (D[j].model.box.symm.continuous.comp ce.snd).fst
  have den := (gap_pos P i j b).ne'
  exact continuousAt_const.add (((continuousAt_const.sub low.continuousAt).div
    (hi.sub low).continuousAt den).mul continuousAt_const)

structure ChordOrder (i : Fin P.index.m) (z : Marks) : Prop where
  positive : ∀ j b, 0<gap P j (cutEnds (K:=K) b z)
  lower : ∀ b j, 0<P.levelOnChord i j b z 0
  width : ∀ b j, P.levelOnChord i j b z 0<P.levelOnChord i j b z 1
  upper : ∀ b j, P.levelOnChord i j b z 1<1
  ordered : ∀ b j k, j<k → P.levelOnChord i j b z 1<P.levelOnChord i k b z 0
  split : ∀ b, F.x (P.site i)∈Ioo (P.levelOnChord i i b z 0) (P.levelOnChord i i b z 1)

theorem chord_order_near (i : Fin P.index.m) : ∀ᶠ z in 𝓝 (P.wallMarks i), P.ChordOrder i z := by
  have holes := P.boxes.return_holes P.index
  have baseL (b j) : P.levelOnChord i j b (P.wallMarks i) 0=P.boxes.returnLeft P.index j := by
    rw [P.levelOnChord_wall]; simp [ChartedResolution.baseFraction,SimultaneousBoxes.returnLeft,sub_eq_add_neg]
  have baseH (b j) : P.levelOnChord i j b (P.wallMarks i) 1=P.boxes.returnRight P.index j := by
    rw [P.levelOnChord_wall]; norm_num [ChartedResolution.baseFraction,SimultaneousBoxes.returnRight]
  have pos (j : Fin P.index.m) (b : Bool) : ∀ᶠ z in 𝓝 (P.wallMarks i), 0<gap P j (cutEnds (K:=K) b z) := by
    have ce := ends_cont (K:=K) b
    exact (((D[j].model.box.symm.continuous.comp ce.snd).fst.sub
      (D[j].model.box.symm.continuous.comp ce.fst).fst).tendsto _).eventually_const_lt (gap_pos P i j b)
  have h (b : Bool) (j : Fin P.index.m) : ∀ᶠ z in 𝓝 (P.wallMarks i),
      (0<P.levelOnChord i j b z 0 ∧ P.levelOnChord i j b z 0<P.levelOnChord i j b z 1 ∧
      P.levelOnChord i j b z 1<1) := by
    have l := P.levelOnChord_continuousAt i j b 0
    have r := P.levelOnChord_continuousAt i j b 1
    exact (l.tendsto.eventually_const_lt ((baseL b j).symm ▸ holes.1 j)).and
      ((l.eventually_lt r (by rw [baseL,baseH]; exact holes.2.1 j)).and
        (r.tendsto.eventually_lt_const ((baseH b j).symm ▸ holes.2.2.1 j)))
  have ord (b : Bool) (j k : Fin P.index.m) : ∀ᶠ z in 𝓝 (P.wallMarks i), j<k →
      P.levelOnChord i j b z 1<P.levelOnChord i k b z 0 := by
    by_cases jk : j<k
    · exact ((P.levelOnChord_continuousAt i j b 1).eventually_lt (P.levelOnChord_continuousAt i k b 0)
        (by rw [baseH,baseL]; exact holes.2.2.2 j k jk)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (jk h).elim)
  have split (b : Bool) : ∀ᶠ z in 𝓝 (P.wallMarks i),
      F.x (P.site i)∈Ioo (P.levelOnChord i i b z 0) (P.levelOnChord i i b z 1) := by
    apply ((P.levelOnChord_continuousAt i i b 0).tendsto.eventually_lt_const ?_).and
      ((P.levelOnChord_continuousAt i i b 1).tendsto.eventually_const_lt ?_)
    · rw [baseL]; exact sub_lt_self _ D[i].radius_pos
    · rw [baseH]; exact lt_add_of_pos_right _ D[i].radius_pos
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (pos j)),
    eventually_all.mpr (fun b => eventually_all.mpr (h b)),
    eventually_all.mpr (fun b => eventually_all.mpr (fun j => eventually_all.mpr (ord b j))),eventually_all.mpr split]
    with z p e o s
  exact ⟨p,fun b j => (e b j).1,fun b j => (e b j).2.1,fun b j => (e b j).2.2,o,s⟩

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
