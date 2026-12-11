import TrexagonCompat
import Trefoil.PrivateActiveCaps

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing Tangle Topology
open scoped Topology
open private chart_at_fraction cutScreen from Trefoil.PrivateChordSections
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

namespace CapData
variable {i : Fin P.index.m} {z : Marks}
variable (C : P.CapData i z) (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G)

private noncomputable def ends (K : AnalyticKnot) (z : Marks) (b : Bool) : Space × Space :=
  if b then (K.curve z.2.1,K.curve z.2.2) else (K.curve z.1.1,K.curve z.1.2)

noncomputable def slab (b : Bool) : Set Time := if b then Icc C.right 1 else Icc 0 C.left

noncomputable def tip (b : Bool) : Time := if b then C.right else C.left

private theorem tip_station (b : Bool) :
    (D[i].model.box.symm (K.curve (if b then z.2.1 else z.1.2))).1=(C.tip b).val := by
  cases b <;> simp only [tip,Bool.false_eq_true,if_false,if_true]
  · rw [←C.left_tip,←D[i].model.source_eq,D[i].model.box.symm_apply_apply]
  · rw [←C.right_tip,←D[i].model.source_eq,D[i].model.box.symm_apply_apply]

include C in
private theorem gap (b : Bool) : (D[i].model.box.symm (ends K z b).2).1 -
    (D[i].model.box.symm (ends K z b).1).1≠0 := by
  have left := C.tip_station false
  have right := C.tip_station true
  have low := C.start_before
  have high := C.end_after
  cases b <;> simp only [ends,tip,Bool.false_eq_true,if_false,if_true] at * <;>
    apply ne_of_gt <;> linarith [C.left.property.1,C.right.property.2]

private theorem fraction_on_slab (b : Bool) (v : Time) (hv : v∈C.slab b) :
    let e := ends K z b
    D[i].fractionAt e v∈Icc (0:ℝ) 1 ∧
      (v≠C.tip b → D[i].fractionAt e v∈Ioo (0:ℝ) 1) := by
  have left := C.tip_station false
  have right := C.tip_station true
  have low := C.start_before
  have high := C.end_after
  cases b
  · simp only [slab,tip,ends,Bool.false_eq_true,if_false,ChartedResolution.fractionAt] at *
    rw [left]
    have len : 0<C.left.val-(D[i].model.box.symm (K.curve z.1.1)).1 := by linarith [C.left.property.1]
    have vlt : (v:ℝ)≤C.left := hv.2
    have p : 0<(v:ℝ)-(D[i].model.box.symm (K.curve z.1.1)).1 := by linarith [v.property.1]
    refine ⟨⟨(div_pos p len).le,(div_le_one len).mpr (by linarith)⟩,fun ne => ⟨div_pos p len,?_⟩⟩
    apply (div_lt_one len).mpr
    exact sub_lt_sub_right (lt_of_le_of_ne vlt (fun eq => ne (Subtype.ext eq))) _
  · simp only [slab,tip,ends,if_true,ChartedResolution.fractionAt] at *
    rw [right]
    have len : 0<(D[i].model.box.symm (K.curve z.2.2)).1-C.right.val := by linarith [C.right.property.2]
    have vlo : (C.right:ℝ)≤v := hv.1
    have p : (v:ℝ)-C.right.val < (D[i].model.box.symm (K.curve z.2.2)).1-C.right.val := by
      linarith [v.property.2]
    refine ⟨⟨div_nonneg (sub_nonneg.mpr vlo) len.le,((div_lt_one len).mpr p).le⟩,fun ne => ⟨?_,(div_lt_one len).mpr p⟩⟩
    exact div_pos (sub_pos.mpr (lt_of_le_of_ne vlo (fun eq => ne (Subtype.ext eq.symm)))) len

include C in
private theorem actual (b : Bool) (v : Time) :
    let e := ends K z b
    D[i].model.box (v.val,cutScreen D[i] e v)=edge e.1 e.2 (D[i].fractionAt e v) := by
  apply D[i].model.box.symm.injective
  rw [D[i].model.box.symm_apply_apply]
  exact Prod.ext (chart_at_fraction D[i] _ (C.gap b) v).symm rfl

private theorem at_tip (b : Bool) :
    D[i].model.first (C.tip b)=cutScreen D[i] (ends K z b) (C.tip b) := by
  have src := D[i].model.source_eq (C.tip b)
  have ret := C.actual b (C.tip b)
  have st := C.tip_station b
  have nz := C.gap b
  have eq : D[i].model.box ((C.tip b).val,D[i].model.first (C.tip b)) =
      D[i].model.box ((C.tip b).val,cutScreen D[i] (ends K z b) (C.tip b)) := by
    rw [src,ret]
    cases b <;> simp only [tip,ends,Bool.false_eq_true,if_false,if_true,ChartedResolution.fractionAt] at *
    · rw [C.left_tip,st,div_self (by simpa only [st] using! nz)]
      simp [edge]
    · rw [C.right_tip,st,sub_self,zero_div]
      simp [edge]
  exact congrArg Prod.snd (D[i].model.box.injective eq)

include G cut in
private theorem noncoincident (b : Bool) {v : Time} (hv : v∈C.slab b) (ne : v≠C.tip b) :
    D[i].model.first v≠cutScreen D[i] (ends K z b) v := by
  intro eq
  have matchPoint := (D[i].model.source_eq v).symm.trans ((congrArg (fun w : ℂ => D[i].model.box (v.val,w)) eq).trans (C.actual b v))
  have inter := (C.fraction_on_slab b v hv).2 ne
  have mono := (P.boxes.exhaustive (P.index.returned i)).1.monotone
  cases b
  · have src : D[i].model.source v∈Icc z.1.1 z.1.2 := ⟨C.retained.1.le.trans (mono hv.1),
      C.left_tip ▸ mono hv.2⟩
    exact disjoint_left.mp cut.firstSimple
      ⟨1-_,⟨sub_pos.mpr inter.2,sub_lt_self _ inter.1⟩,(EndpointBall.revEdge _ _ _).trans matchPoint.symm⟩
      (mem_image_of_mem K.curve src)
  · have src : D[i].model.source v∈Icc z.2.1 z.2.2 := ⟨C.right_tip ▸ mono hv.1,
      (mono hv.2).trans C.retained.2.le⟩
    exact disjoint_left.mp cut.secondSimple
      ⟨1-_,⟨sub_pos.mpr inter.2,sub_lt_self _ inter.1⟩,(EndpointBall.revEdge _ _ _).trans matchPoint.symm⟩
      (mem_image_of_mem K.curve src)

noncomputable def fiber (b : Bool) (v u : Time) : Space := D[i].model.box (v.val,
  (1-(u:ℝ)) • D[i].model.first v + (u:ℝ) • cutScreen D[i] (ends K z b) v)
theorem fiber_continuous (b : Bool) :
    Continuous (fun p : Time × Time => fiber (P:=P) (i:=i) (z:=z) b p.1 p.2) := by
  unfold fiber
  fun_prop

include G cut in

theorem fiber_geometry (b : Bool) (v : Time) (hv : v∈C.slab b) :
    let e := ends K z b
    let f := fiber (P:=P) (i:=i) (z:=z) b
    f v 0=K.curve (D[i].model.source v) ∧ f v 1=edge e.1 e.2 (D[i].fractionAt e v) ∧
    (∀ u, f v u∈F.solidBox D[i]) ∧
    (∀ w u u', f v u=f w u' → v=w) ∧
    (∀ u u', f v u=f v u' ↔ u=u' ∨ v=C.tip b) := by
  let e := ends K z b
  let q := cutScreen D[i] e v
  let p := D[i].model.first v
  have portion := C.fraction_on_slab b v hv
  let w : Time := ⟨D[i].fractionAt e v,portion.1⟩
  have small : ‖q‖<1 := by
    have size := C.small b w
    have patch := C.actual b v
    cases b <;> simpa only [w,e,ends,Bool.false_eq_true,if_false,if_true,←patch,
      Homeomorph.symm_apply_apply] using! size
  dsimp only
  refine ⟨by simpa [fiber] using! D[i].model.source_eq v,by simpa [fiber] using! C.actual b v,?_,?_,?_⟩
  · intro u
    refine ⟨_,⟨v.property,ball_subset_closedBall ?_⟩,rfl⟩
    exact convex_ball (0:ℂ) 1 (mem_ball_zero_iff.mpr (D[i].model.source_inside v)) (mem_ball_zero_iff.mpr small)
      (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
  · intro w u u' eq
    exact Subtype.ext (congrArg Prod.fst (D[i].model.box.injective eq))
  · intro u u'
    constructor
    · intro eq
      by_cases hit : v=C.tip b
      · exact .inr hit
      left
      have val := congrArg Prod.snd (D[i].model.box.injective eq)
      change (1-(u:ℝ)) • p+(u:ℝ) • q=(1-(u':ℝ)) • p+(u':ℝ) • q at val
      have diff : ((u:ℝ)-u') • (q-p)=0 := by
        calc _ = ((1-(u:ℝ)) • p+(u:ℝ) • q)-((1-(u':ℝ)) • p+(u':ℝ) • q) := by module
             _ = 0 := sub_eq_zero.mpr val
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_right
        (sub_ne_zero.mpr (C.noncoincident G cut b hv hit).symm)))
    · rintro (rfl|rfl)
      · rfl
      · simp only [fiber,←C.at_tip b,←add_smul,sub_add_cancel,one_smul]

theorem strips_disjoint :
    Disjoint (⋃ v∈C.slab false, range (fiber (P:=P) (i:=i) (z:=z) false v))
      (⋃ v∈C.slab true, range (fiber (P:=P) (i:=i) (z:=z) true v)) := by
  apply disjoint_left.mpr
  intro x h₀ h₁
  obtain ⟨v,hv,u,rfl⟩ := mem_iUnion₂.mp h₀
  obtain ⟨w,hw,s,eq⟩ := mem_iUnion₂.mp h₁
  have same : w=v := Subtype.ext (congrArg Prod.fst (D[i].model.box.injective eq))
  exact (not_le_of_gt C.order.2.1) (hw.1.trans (same.symm ▸ hv.2))

end CapData

theorem prepared_links_with_active_caps (F : WallData K a t) (kn : ¬IsUnknot (range K.curve))
    (nh : ¬HasTrefoilHexagon K) :
    ∃ (P : F.ProtectedCube) (m : P.RoomMargin), ∀ i : Fin P.index.m,
      ∃ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), Nonempty (PreparedPrivate i z m) ∧ Nonempty (P.CapData i z) := by
  obtain ⟨P,m,frequent⟩ := prepared_private_links F kn nh
  refine ⟨P,m,fun i => ((frequent i).and_eventually (P.cap_data_near i)).mono ?_⟩
  rintro z ⟨⟨A⟩,caps⟩
  exact ⟨⟨A⟩,caps A.cut.order.2.1⟩

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
