import TrexagonCompat
import Trefoil.PrivateCapHeight

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t}

structure ProtectedCube.CapObserver (P : F.ProtectedCube) (i : Fin P.index.m) where
  height : Space →L[ℝ] ℝ
  radius : ℝ
  positive : 0<radius
  source : StrictMonoOn (height ∘ K.curve) (ball (P.site i) radius)
  opened : IsOpen (P.rooms (P.index.returned i))
  localizes : ∀ s∈Icc P.L P.U, K.curve s∈P.rooms (P.index.returned i) → s∈ball (P.site i) radius

theorem prepared_caps_with_heights (F : WallData K a t)
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ (P : F.ProtectedCube) (m : P.RoomMargin) (view : ∀ i, P.CapObserver i), P.L<a ∧
      ∀ i : Fin P.index.m, ∃ᶠ z : Marks in 𝓝 (P.wallMarks i),
        Nonempty (ProtectedCube.PreparedPrivate i z m) ∧ Nonempty (P.CapData i z) ∧
        (∀ b : Bool, (view i).height (ProtectedCube.cutEnds (K:=K) b z).2 <
          (view i).height (ProtectedCube.cutEnds (K:=K) b z).1) ∧
        Icc z.1.1 z.2.2⊆Icc P.L P.U := by
  choose p r rp mono decreases using F.private_cap_height
  obtain ⟨P,m,regions,lo,stable⟩ := F.cube_with_stable_protection_on kn free
    (fun j => ball j.val (r j)) (fun _ => isOpen_ball) (fun j => mem_ball_self (rp j))
  let view (i : Fin P.index.m) : P.CapObserver i :=
    ⟨p _,r _,rp _,mono _,(regions _).1,(regions _).2⟩
  refine ⟨P,m,view,lo,fun i => ?_⟩
  have marks := ProtectedCube.prepared_private_links_on kn free m stable i
  have left := ((continuous_fst.fst : Continuous (fun z : Marks => z.1.1)).tendsto (P.wallMarks i)).eventually_const_lt lo
  have right := ((continuous_snd.snd : Continuous (fun z : Marks => z.2.2)).tendsto (P.wallMarks i)).eventually_lt_const P.upper
  apply (marks.and_eventually ((P.cap_data_near i).and ((decreases (P.index.returned i)).and (left.and right)))).mono
  rintro z ⟨⟨A⟩,cap,down,l,r⟩
  exact ⟨⟨A⟩,cap A.cut.order.2.1,down,fun x hx => ⟨l.le.trans hx.1,hx.2.trans r.le⟩⟩

namespace ProtectedCube
open private ends from Trefoil.PrivateCapStrips
open private level_continuous from Trefoil.PrivateCapDisks
variable {P : F.ProtectedCube} {i : Fin P.index.m} {z : Marks}
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

namespace CapData
variable (C : P.CapData i z)

noncomputable def sourceLeg (b : Bool) : C(Time,Space) := ⟨fun s => K.curve (D[i].model.source (C.level b s)),
  (K.analytic.contDiff (n:=1)).continuous.comp (D[i].model.source.continuous.comp (level_continuous C b))⟩

noncomputable def returnLeg (b : Bool) : C(Time,Space) :=
  let e := cutEnds (K:=K) b z
  ⟨fun s => edge e.1 e.2 (D[i].fractionAt e (C.level b s)),by
    have h := continuous_subtype_val.comp (level_continuous C b)
    unfold ChartedResolution.fractionAt edge
    fun_prop⟩

theorem legs_in_box (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) (b : Bool) (s : Time) :
    C.sourceLeg b s∈F.solidBox D[i] ∧ C.returnLeg b s∈F.solidBox D[i] := by
  have g := C.fiber_geometry G cut b (C.level b s) (C.level_mem b s)
  exact ⟨(show fiber (P:=P) (i:=i) (z:=z) b (C.level b s) 0=C.sourceLeg b s from g.1) ▸ g.2.2.1 0,
    (show fiber (P:=P) (i:=i) (z:=z) b (C.level b s) 1=C.returnLeg b s from g.2.1) ▸ g.2.2.1 1⟩

theorem legs_join (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) (b : Bool) :
    C.sourceLeg b 1=C.returnLeg b 1 := by
  have g := C.fiber_geometry G cut b (C.level b 1) (C.level_mem b 1)
  exact g.1.symm.trans (((g.2.2.2.2 0 1).mpr (.inr (by
    cases b <;> apply Subtype.ext <;> simp [level,tip]))).trans g.2.1)

private theorem level_order (b : Bool) :
    if b then StrictAnti (C.level b) else StrictMono (C.level b) := by
  cases b
  · intro s t h
    change s.val*C.left.val<t.val*C.left.val
    exact mul_lt_mul_of_pos_right (show s.val<t.val from h) C.order.1
  · intro s t h
    change 1-t.val*(1-C.right.val)<1-s.val*(1-C.right.val)
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right (show s.val<t.val from h)
      (sub_pos.mpr (show C.right.val<1 from C.order.2.2))) 1

include C in
private theorem fraction_increasing (b : Bool) :
    StrictMono (fun v : Time => D[i].fractionAt (cutEnds (K:=K) b z) v) := by
  have l := C.left_tip
  have r := C.right_tip
  have v (s : Time) : (D[i].model.box.symm (K.curve (D[i].model.source s))).1=s.val := by
    rw [←D[i].model.source_eq,D[i].model.box.symm_apply_apply]
  have pos : 0<(D[i].model.box.symm (cutEnds (K:=K) b z).2).1-(D[i].model.box.symm (cutEnds (K:=K) b z).1).1 := by
    cases b
    · change 0<(D[i].model.box.symm (K.curve z.1.2)).1-(D[i].model.box.symm (K.curve z.1.1)).1
      rw [←l,v]
      linarith [C.start_before,C.left.property.1]
    · change 0<(D[i].model.box.symm (K.curve z.2.2)).1-(D[i].model.box.symm (K.curve z.2.1)).1
      rw [←r,v]
      linarith [C.end_after,C.right.property.2]
  intro s t h
  exact div_lt_div_of_pos_right (sub_lt_sub_right (show s.val<t.val from h) _) pos

noncomputable def orientedHeight (O : P.CapObserver i) (b : Bool) : Space →L[ℝ] ℝ := if b then -O.height else O.height

theorem leg_height_orders (O : P.CapObserver i) (b : Bool)
    (down : O.height (cutEnds (K:=K) b z).2<O.height (cutEnds (K:=K) b z).1) :
    StrictMono (orientedHeight O b ∘ C.sourceLeg b) ∧
    StrictAnti (orientedHeight O b ∘ C.returnLeg b) := by
  have in_ball (v : Time) : D[i].model.source v∈ball (P.site i) O.radius := by
    have data := P.boxes.exhaustive (P.index.returned i)
    apply O.localizes _ (Ioo_subset_Icc_self (data.2.2.2.1 v)) (data.2.2.2.2.2.1 ?_)
    rw [←D[i].model.source_eq]
    exact ⟨(v.val,D[i].model.first v),⟨v.property,mem_closedBall_zero_iff.mpr (D[i].model.source_inside v).le⟩,rfl⟩
  have inc : StrictMono (fun v : Time => O.height (K.curve (D[i].model.source v))) :=
    fun s t h => O.source (in_ball _) (in_ball _) ((P.boxes.exhaustive _).1 h)
  let e := cutEnds (K:=K) b z
  have anti : StrictAnti (fun v : ℝ => O.height (edge e.1 e.2 v)) := by
    intro s t h
    simp only [edge,map_add,map_smul,smul_eq_mul]
    change (1-t)*O.height e.1+t*O.height e.2<(1-s)*O.height e.1+s*O.height e.2
    nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr down)]
  have ret := anti.comp_strictMono (C.fraction_increasing b)
  cases b
  · exact ⟨inc.comp (C.level_order false),ret.comp_strictMono (C.level_order false)⟩
  · exact ⟨fun s t h => neg_lt_neg (inc ((C.level_order true) h)),
      fun s t h => neg_lt_neg (ret ((C.level_order true) h))⟩

end CapData
end ProtectedCube
end
end Trefoil.Nondevelopable.WallData
