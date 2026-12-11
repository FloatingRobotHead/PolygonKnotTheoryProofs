import TrexagonCompat
import Trefoil.PrivateCapObservers

namespace Trefoil.Nondevelopable.WallData.ProtectedCube.CapData
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing
open scoped Topology
open private station_edge from Trefoil.PrivateChordSections
open private screen_edge from Trefoil.PrivateActiveCaps
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube} {i : Fin P.index.m}
variable {z : Marks} (C : P.CapData i z)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

noncomputable def slabLo (b : Bool) : ℝ := if b then C.right.val else 0
noncomputable def slabHi (b : Bool) : ℝ := if b then 1 else C.left.val

noncomputable def capCell (b : Bool) : Set Space :=
  D[i].model.box '' (Icc (C.slabLo b) (C.slabHi b) ×ˢ closedBall (0:ℂ) 1)

theorem cell_mem (b : Bool) (x : Space) : x∈C.capCell b ↔
    (D[i].model.box.symm x).1∈Icc (C.slabLo b) (C.slabHi b) ∧
      (D[i].model.box.symm x).2∈closedBall (0:ℂ) 1 := by
  constructor
  · rintro ⟨p,h,rfl⟩; simpa only [Homeomorph.symm_apply_apply] using! h
  · intro h; exact ⟨_,h,D[i].model.box.apply_symm_apply x⟩

theorem cell_convex (b : Bool) : Convex ℝ (C.capCell b) := by
  apply convex_iff_segment_subset.mpr
  intro x hx y hy
  rw [segment_eq_image]
  rintro _ ⟨v,hv,rfl⟩
  have X := (C.cell_mem b x).mp hx
  have Y := (C.cell_mem b y).mp hy
  apply (C.cell_mem b _).mpr
  change (D[i].model.box.symm (edge x y v)).1∈Icc _ _ ∧ (D[i].model.box.symm (edge x y v)).2∈_
  rw [station_edge,screen_edge P]
  have av := sub_nonneg.mpr hv.2
  have c := convex_Icc (C.slabLo b) (C.slabHi b) X.1 Y.1 av hv.1 (sub_add_cancel ..)
  refine ⟨?_,convex_closedBall (0:ℂ) 1 X.2 Y.2 av hv.1 (sub_add_cancel ..)⟩
  convert! c using 1
  simp only [smul_eq_mul]
  ring

theorem cell_solid (b : Bool) : C.capCell b⊆F.solidBox D[i] := by
  rintro _ ⟨⟨v,w⟩,⟨hv,hw⟩,rfl⟩
  refine ⟨(v,w),⟨⟨?_,?_⟩,hw⟩,rfl⟩
  · cases b
    · exact hv.1
    · exact C.right.property.1.trans hv.1
  · cases b
    · exact hv.2.trans C.left.property.2
    · exact hv.2

theorem cell_legs (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) (b : Bool) :
    range (C.sourceLeg b)⊆C.capCell b ∧ range (C.returnLeg b)⊆C.capCell b := by
  have f (s u : Time) : fiber (P:=P) (i:=i) (z:=z) b (C.level b s) u∈C.capCell b := by
    have geo := C.fiber_geometry G cut b (C.level b s) (C.level_mem b s)
    obtain ⟨⟨v,w⟩,⟨_,hw⟩,eq⟩ := geo.2.2.1 u
    apply (C.cell_mem b _).mpr
    constructor
    · have h := C.level_mem b s
      cases b <;> simpa only [fiber,Homeomorph.symm_apply_apply,slab,slabLo,slabHi,
        Bool.false_eq_true,if_false,if_true,Set.mem_Icc] using! h
    · rw [←eq,Homeomorph.symm_apply_apply]; exact hw
  have atTime (s : Time) := C.fiber_geometry G cut b (C.level b s) (C.level_mem b s)
  refine ⟨?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact (show fiber (P:=P) (i:=i) (z:=z) b (C.level b s) 0=C.sourceLeg b s from (atTime s).1) ▸ f s 0
  · rintro _ ⟨s,rfl⟩
    exact (show fiber (P:=P) (i:=i) (z:=z) b (C.level b s) 1=C.returnLeg b s from (atTime s).2.1) ▸ f s 1

noncomputable def halfRoom (b : Bool) : Set Space := if b then
    {x | (C.left.val+C.right.val)/2<(D[i].model.box.symm x).1} else
    {x | (D[i].model.box.symm x).1<(C.left.val+C.right.val)/2}

theorem halfRoom_open (b : Bool) : IsOpen (C.halfRoom b) := by
  cases b
  · exact isOpen_lt D[i].model.box.symm.continuous.fst continuous_const
  · exact isOpen_lt continuous_const D[i].model.box.symm.continuous.fst

theorem halfRoom_disjoint : Disjoint (C.halfRoom false) (C.halfRoom true) :=
  disjoint_left.mpr fun x h k => lt_asymm (show (D[i].model.box.symm x).1<(C.left.val+C.right.val)/2 from h) k

theorem cell_in_halfRoom (b : Bool) : C.capCell b⊆C.halfRoom b := by
  intro x hx
  have bounds := ((C.cell_mem b x).mp hx).1
  have strict : C.left.val<C.right.val := C.order.2.1
  cases b
  · change _<(C.left.val+C.right.val)/2
    exact bounds.2.trans_lt (by change C.left.val<_; linarith)
  · change (C.left.val+C.right.val)/2<_
    exact lt_of_lt_of_le (by change _<C.right.val; linarith) bounds.1

theorem ambient_cap_pair (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G)
    (O : P.CapObserver i) (down : ∀ b : Bool, O.height (cutEnds (K:=K) b z).2<O.height (cutEnds (K:=K) b z).1)
    {U : Set Space} (opened : IsOpen U) (inside : F.solidBox D[i]⊆U) :
    ∃ H : Bool → Space ≃ₜ Space,
      (∀ b x, x∉U ∩ C.halfRoom b ∨
        orientedHeight O b x∉Ioo (orientedHeight O b (C.sourceLeg b 0))
          (orientedHeight O b (C.returnLeg b 0)) → H b x=x) ∧
      (∀ b, H b '' (range (C.sourceLeg b) ∪ range (C.returnLeg b)) =
        segment ℝ (C.sourceLeg b 0) (C.returnLeg b 0)) := by
  have one (b : Bool) := Cap.straighten_two_legs (C.sourceLeg b) (C.returnLeg b) (orientedHeight O b)
    (C.legs_join G cut b) (C.leg_height_orders O b (down b)).1 (C.leg_height_orders O b (down b)).2
    (C.cell_convex b) (C.cell_legs G cut b).1 (C.cell_legs G cut b).2
    (subset_inter ((C.cell_solid b).trans inside) (C.cell_in_halfRoom b)) (opened.inter (C.halfRoom_open b))
  choose H _ _ _ fix img using one
  exact ⟨fun b => H b 1,fun b => fix b 1,img⟩

end
end Trefoil.Nondevelopable.WallData.ProtectedCube.CapData
