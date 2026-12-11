import TrexagonCompat
import Trefoil.PrivateSurgeryMotion
import Trefoil.PrivateCapSlide
import Trefoil.PrivateLinkCompletion

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing Tangle GraphMetric
open scoped Topology
open private weight hat band_corner from Trefoil.PrivateSurgeryMotion
open private band_source band_return from Trefoil.PhysicalSwitchSurgery
open private ends from Trefoil.PrivateCapStrips
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

private theorem inactive_ends (i j : Fin P.index.m) (ne : j≠i) (b : Bool) (z : Marks) :
    cutEnds (K:=K) (P.endBit i j b) z=spectatorEnds (F:=F) (P.index.returned i) (P.index.returned j) z := by
  rcases lt_or_gt_of_ne ne with left|right
  · have h := P.index.return_order left
    have he : ¬i.val<j.val+1 := by have := Fin.lt_def.mp left; omega
    have hj : ¬i.val<j.val := (Fin.lt_def.mp left).asymm
    cases b <;> simp [endBit,rightOfCut,cutEnds,spectatorEnds,h,he,hj]
  · have h := (P.index.return_order right).asymm
    have he : i.val<j.val+1 := by have := Fin.lt_def.mp right; omega
    have hj := Fin.lt_def.mp right
    cases b <;> simp [endBit,rightOfCut,cutEnds,spectatorEnds,h,he,hj]

private noncomputable def shiftLinear (j : Fin P.index.m) : ℂ →L[ℝ] Space :=
  F.toRulingFrame.comparisonFiber (P.boxes.shear (P.index.returned j)) (F.x (P.site j))
    (D[j].scale*F.speed (P.site j)) (D[j].scale*F.endSpeed)

private theorem box_add (j : Fin P.index.m) (x : ℝ) (p q : ℂ) :
    D[j].model.box (x,p+q)=D[j].model.box (x,p)+P.shiftLinear j q := by
  rw [D[j].chart]
  apply sub_eq_iff_eq_add'.mp
  simpa only [Prod.mk_add_mk,add_zero] using! F.toRulingFrame.comparisonChart_fiber_increment (P.boxes.shear (P.index.returned j)) (F.x (P.site j))
    D[j].radius (D[j].scale*F.speed (P.site j)) (D[j].scale*F.endSpeed) D[j].radius_pos.ne'
    (mul_ne_zero D[j].scale_pos.ne' (F.nonzero _ (P.index.returned j).property))
    (mul_ne_zero D[j].scale_pos.ne' F.endNonzero) (x,p) q

private theorem actual_face_caps (i : Fin P.index.m) (z : Marks) (C : P.CapData i z)
    (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G)
    (physical : ∀ (j : Fin P.index.m) (b : Bool) (v : Time), P.privateFacePoint i j b v z =
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v))
    (b : Bool) (u : Time) :
    P.shiftedArc i z (i,b) u =
      edge (CapData.fiber (P:=P) (i:=i) (z:=z) b (C.level b 0) 0)
        (CapData.fiber (P:=P) (i:=i) (z:=z) b (C.level b 0) 1) u := by
  have station : C.level b 0=endTime b := by
    cases b <;> apply Subtype.ext <;> simp [CapData.level,endTime]
  have choice : P.endBit i i b=b := by
    cases b <;> simp [endBit,rightOfCut]
  have geom := C.fiber_geometry G cut b (C.level b 0) (C.level_mem b 0)
  rw [geom.1,geom.2.1,station]
  have eq : ends K z b=cutEnds (K:=K) b z := by cases b <;> rfl
  rw [eq,←physical]
  let X := D[i].model.box ((endTime b).val,D[i].model.first (endTime b))
  let Y := D[i].model.box ((endTime b).val,0)
  let Q := P.privateFacePoint i i b (endTime b) z
  have src : P.localSurgeryArc i (i,b) 0=X := by
    simpa [localSurgeryArc,localParam,X,endTime] using! band_corner P i i b false
  have ret : P.localSurgeryArc i (i,b) 1=Y := by
    simpa [localSurgeryArc,localParam,Y,endTime] using! band_corner P i i b true
  have d : P.faceShift i i b z=Q-Y := by simp only [faceShift,choice,Q,Y]
  have sh : P.shiftedArc i z (i,b) u=P.localSurgeryArc i (i,b) u+u.val • P.faceShift i i b z := by
    cases b <;> simp [shiftedArc,weight]
  rw [sh,P.local_cap_edge i b u,src,ret,d,←D[i].model.source_eq]
  change edge X Y u+u.val • (Q-Y)=edge X Q u
  unfold edge
  module

private theorem spectator_matches (i j : Fin P.index.m) (ne : j≠i)
    (z : Marks) (A : P.boxes.PrivateMotion (P.index.returned i) z)
    (physical : ∀ (j : Fin P.index.m) (b : Bool) (v : Time), P.privateFacePoint i j b v z =
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v))
    (v : Time) :
    let k := P.index.returned j
    let e := spectatorEnds (F:=F) (P.index.returned i) k z
    P.shiftedArc i z (j,false) v=A.map 1 (K.curve (D[j].model.source v)) ∧
    P.shiftedArc i z (j,true) v=A.map 1 (edge e.1 e.2 (D[j].fractionAt e v)) := by
  let site := P.index.returned j
  let k : {j : Site (K:=K) (a:=a) (d:=t) // j≠P.index.returned i} :=
    ⟨site,fun eq => ne (P.index.returned.injective eq)⟩
  let e := spectatorEnds (F:=F) (P.index.returned i) site z
  let q := (A.data k).screen
  have shift (b) : P.faceShift i j b z=P.shiftLinear j (q (endTime b)) := by
    unfold faceShift
    rw [physical,P.inactive_ends i j ne]
    have marks := (A.data k).marks (endTime b)
    change D[j].model.box ((endTime b).val,q (endTime b))=edge e.1 e.2 (D[j].fractionAt e (endTime b)) at marks
    rw [←marks]
    have h := P.box_add j (endTime b) 0 (q (endTime b))
    simpa only [zero_add,add_sub_cancel_left] using! congrArg (fun p => p-D[j].model.box ((endTime b).val,0)) h
  constructor
  · rw [A.source k]
    simpa [shiftedArc,localSurgeryArc,localParam,weight,ne,endTime] using! band_source P.boxes site (P.color i) v
  · rw [A.chord k]
    have rail := band_return P.boxes site (P.color i) v
    have base : P.localSurgeryArc i (j,true) v=
        D[j].model.box (v.val,elbow 0 (turnMark (P.color i)) 0 v) := by
      simpa [localSurgeryArc,localParam,ne,endTime,strand,slabPoint] using! rail
    have expr : elbow (q 0) (turnMark (P.color i)) (q 1) v =
        elbow 0 (turnMark (P.color i)) 0 v + (hat false v • q 0 + hat true v • q 1) := by
      simp [elbow,hat]
      abel
    change P.shiftedArc i z (j,true) v = strand D[j].model.box 0 1
      (elbow (q 0) (turnMark (P.color i)) (q 1)) v
    simp only [strand,slabPoint,sub_zero,one_mul,zero_add,mul_one]
    rw [expr,P.box_add]
    simp only [shiftedArc,weight,if_neg ne,if_true,base,shift,endTime,map_add,map_smul]

structure CappedComparison (i : Fin P.index.m) (z : Marks) {m : P.RoomMargin}
    (A : PreparedPrivate i z m) (C : P.CapData i z) (η : ℝ) where
  map : Space ≃ₜ Space
  small : ∀ x, dist (map x) x<η
  exterior : ∀ k s, map (P.boxes.baseExterior P.index k s)=P.cutExterior i z k s
  source : ∀ j, j≠i → ∀ s, map (P.localSurgeryArc i (j,false) s)=
    A.motion.map 1 (K.curve (D[j].model.source s))
  returned : ∀ j, j≠i → ∀ s,
    let e := spectatorEnds (F:=F) (P.index.returned i) (P.index.returned j) z
    map (P.localSurgeryArc i (j,true) s)=A.motion.map 1 (edge e.1 e.2 (D[j].fractionAt e s))
  active : ∀ b (s : Time), map (P.localSurgeryArc i (i,b) s)=
    edge (CapData.fiber (P:=P) (i:=i) (z:=z) b (C.level b 0) 0)
      (CapData.fiber (P:=P) (i:=i) (z:=z) b (C.level b 0) 1) s
  surgery : map '' (P.surgery i (fun _ => P.color i))=⋃ k, range (P.cutGraph i z k)

theorem capped_comparison_near (i : Fin P.index.m) (ab : a<t) {η : ℝ} (positive : 0<η) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∀ (m : P.RoomMargin) (A : PreparedPrivate i z m)
      (C : P.CapData i z), Nonempty (P.CappedComparison i z A C η) := by
  filter_upwards [P.capped_surgery_transport i ab positive,P.privateFacePoint_physical i]
    with z hw face
  obtain ⟨H,_,_,_,small,marked,whole⟩ := hw
  intro m A C
  refine ⟨⟨H 1,small 1,fun k s => marked (Sum.inl k) s,?_,?_,?_,whole⟩⟩
  · intro j ne s
    exact (marked (Sum.inr (j,false)) s).trans ((P.spectator_matches i j ne z A.motion face s).1)
  · intro j ne s
    exact (marked (Sum.inr (j,true)) s).trans ((P.spectator_matches i j ne z A.motion face s).2)
  · intro b s
    exact (marked (Sum.inr (i,b)) s).trans (P.actual_face_caps i z C A.plane A.cut face b s)

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
