import TrexagonCompat
import CentralCapGeometry

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem increasing_interval_image (f : ℝ → ℝ) (cf : Continuous f)
    (mono : Monotone f) {a b : ℝ} (ab : a≤b) :
    f '' Icc a b=Icc (f a) (f b) :=
  Subset.antisymm mono.image_Icc_subset (intermediate_value_Icc ab cf.continuousOn)

private theorem decreasing_interval_image (f : ℝ → ℝ) (cf : Continuous f)
    (mono : Antitone f) {a b : ℝ} (ab : a≤b) :
    f '' Icc a b=Icc (f b) (f a) :=
  Subset.antisymm mono.image_Icc_subset (intermediate_value_Icc' ab cf.continuousOn)

theorem left_ray_image (A B : Space) {w r : ℝ} (wp : 0<w) (rw : r≤w) :
    edge (edge A B w) A '' Icc (r/w) 1 = edge A B '' Icc 0 (w-r) := by
  let f (s : ℝ) := w*(1-s)
  have anti : Antitone f := fun _ _ h =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) wp.le
  have ends : f 1=0 ∧ f (r/w)=w-r := by
    constructor
    · simp [f]
    · dsimp [f]; field_simp
  have image := decreasing_interval_image f (by dsimp [f]; fun_prop) anti
    ((div_le_one wp).mpr rw)
  rw [ends.1,ends.2] at image
  have eq : edge (edge A B w) A=edge A B ∘ f := by
    funext s
    dsimp [Function.comp_def,f,edge]
    module
  rw [eq,image_comp,image]

theorem right_ray_image (A B : Space) {w r : ℝ} (wp : 0<1-w) (rw : r≤1-w) :
    edge (edge A B w) B '' Icc (r/(1-w)) 1 = edge A B '' Icc (w+r) 1 := by
  let f (s : ℝ) := w+(1-w)*s
  have mono : Monotone f := fun _ _ h =>
    add_le_add_right (mul_le_mul_of_nonneg_left h wp.le) w
  have ends : f (r/(1-w))=w+r ∧ f 1=1 := by
    constructor
    · dsimp [f]; field_simp
    · dsimp [f]; ring
  have image := increasing_interval_image f (by dsimp [f]; fun_prop) mono
    ((div_le_one wp).mpr rw)
  rw [ends.1,ends.2] at image
  have eq : edge (edge A B w) B=edge A B ∘ f := by
    funext s
    dsimp [Function.comp_def,f,edge]
    module
  rw [eq,image_comp,image]

theorem reversed_edge_image (A B : Space) :
    edge A B '' Icc (0:ℝ) 1=edge B A '' Icc (0:ℝ) 1 := by
  ext x
  constructor <;> rintro ⟨u,hu,rfl⟩ <;>
    refine ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩ <;>
    dsimp [edge] <;> module

theorem edge_time_range (A B : Space) :
    range (fun u : Time => edge A B u)=edge A B '' Icc (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩; exact ⟨u,u.property,rfl⟩
  · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩

private theorem split_interval {a b c : ℝ} (ab : a≤b) (bc : b≤c) :
    Icc a c=Icc a b ∪ Icc b c := by
  ext x
  constructor
  · intro hx
    rcases le_total x b with h|h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩
  · rintro (h|h)
    · exact ⟨h.1,h.2.trans bc⟩
    · exact ⟨ab.trans h.1,h.2⟩

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

theorem editedSource_cut_interval {u v : ℝ} (up : 0≤u) (uv : u≤v) (vu : v≤1) :
    E.D.editedSource '' Icc (C.cutTime u) (C.cutTime v)=
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc u v := by
  have ci : Continuous C.cutTime := by
    change Continuous (fun u : ℝ => (E.D.cut C.i).1+u*((E.D.cut C.i).2-(E.D.cut C.i).1))
    fun_prop
  rw [←increasing_interval_image C.cutTime ci C.cutTime_strict.monotone uv,←image_comp]
  apply image_congr
  intro x hx
  exact C.cutTime_point ⟨up.trans hx.1,hx.2.trans vu⟩

theorem central_early_corner_trace
    (affine : ∀ p q t, C.box E.b ((1-t) • p+t • q) =
      edge (C.box E.b p) (C.box E.b q) t) :
    C.componentTrace E.b false =
      E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
      asymmetricCorner C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1)
        (C.radius/C.w) (C.radius/C.v) '' Icc (-1:ℝ) 1 := by
  obtain ⟨hv,hw,rv,rw,_,_⟩ := C.central_fraction_bounds
  have α : C.radius/C.w∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hw.1,(div_lt_one hw.1).mpr rw⟩
  have β : C.radius/C.v∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hv.1,(div_lt_one hv.1).mpr rv⟩
  have lf : C.fixedMark E.b (face false)=C.v-C.radius := by
    norm_num [fixedMark,face,C.atEvent.2.1]; ring
  have lr : C.movingMark E.b (face false)=C.w-C.radius := by
    norm_num [movingMark,face,C.atEvent.2.2]; ring
  have active : C.v-C.radius∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith [C.positive,hv.2]⟩
  have ltcut : (E.D.cut C.i).1≤C.cutTime (C.v-C.radius) := by
    simpa [cutTime] using! C.cutTime_strict.monotone active.1
  have split : E.D.editedSource '' C.sourceTail E.b false =
      E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc 0 (C.v-C.radius) := by
    change E.D.editedSource '' Icc E.a (C.cutTime (C.fixedMark E.b (face false)))=_
    rw [lf,split_interval (E.D.order C.i C.site).1.le ltcut,image_union]
    congr 1
    have trace := C.editedSource_cut_interval (u:=0) le_rfl active.1 active.2
    simpa [cutTime] using! trace
  have retRay : edge C.crossingPoint (K.curve E.a) '' Icc (C.radius/C.w) 1 =
      edge (K.curve E.a) (K.curve E.b) '' Icc 0 (C.w-C.radius) := by
    rw [show C.crossingPoint=edge (K.curve E.a) (K.curve E.b) C.w from C.crossing]
    exact left_ray_image _ _ hw.1 rw.le
  have srcRay : edge C.crossingPoint (K.curve (E.D.cut C.i).1) '' Icc (C.radius/C.v) 1 =
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc 0 (C.v-C.radius) :=
    left_ray_image _ _ hv.1 rv.le
  have retFoot : edge C.crossingPoint (K.curve E.a) (C.radius/C.w) =
      edge (K.curve E.a) (K.curve E.b) (C.w-C.radius) := by
    rw [show C.crossingPoint=edge (K.curve E.a) (K.curve E.b) C.w from C.crossing]
    exact (left_foot_on_ray _ _ hw.1.ne').symm
  have srcFoot : edge C.crossingPoint (K.curve (E.D.cut C.i).1) (C.radius/C.v) =
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) (C.v-C.radius) :=
    (left_foot_on_ray _ _ hv.1.ne').symm
  rw [C.central_component_formula affine false,split,lf,lr,edge_time_range,
    asymmetricCorner_trace α β,retRay,srcRay,retFoot,srcFoot,
    reversed_edge_image (edge (K.curve E.a) (K.curve E.b) (C.w-C.radius))]
  change ((_ ∪ _) ∪ edge (K.curve E.a) (K.curve E.b) '' Icc 0 (C.movingMark E.b (face false))) ∪ _ = _
  rw [lr]
  ac_rfl

theorem central_late_corner_trace
    (affine : ∀ p q t, C.box E.b ((1-t) • p+t • q) =
      edge (C.box E.b p) (C.box E.b q) t) :
    C.componentTrace E.b true =
      E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪
      asymmetricCorner C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2)
        (C.radius/(1-C.w)) (C.radius/(1-C.v)) '' Icc (-1:ℝ) 1 := by
  obtain ⟨hv,hw,_,_,rv,rw⟩ := C.central_fraction_bounds
  have α : C.radius/(1-C.w)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hw.2),(div_lt_one (sub_pos.mpr hw.2)).mpr rw⟩
  have β : C.radius/(1-C.v)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hv.2),(div_lt_one (sub_pos.mpr hv.2)).mpr rv⟩
  have rf : C.fixedMark E.b (face true)=C.v+C.radius := by
    norm_num [fixedMark,face,C.atEvent.2.1]
  have rr : C.movingMark E.b (face true)=C.w+C.radius := by
    norm_num [movingMark,face,C.atEvent.2.2]
  have active : C.v+C.radius∈Icc (0:ℝ) 1 := ⟨by linarith [C.positive,hv.1],by linarith⟩
  have cutle : C.cutTime (C.v+C.radius)≤(E.D.cut C.i).2 := by
    simpa [cutTime] using! C.cutTime_strict.monotone active.2
  have rb : (E.D.cut C.i).2≤E.b :=
    ((E.D.order C.i C.site).2.2.2.trans (E.times.2.1.trans E.times.2.2.1)).le
  have split : E.D.editedSource '' C.sourceTail E.b true =
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc (C.v+C.radius) 1 ∪
      E.D.editedSource '' Icc (E.D.cut C.i).2 E.b := by
    change E.D.editedSource '' Icc (C.cutTime (C.fixedMark E.b (face true))) E.b=_
    rw [rf,split_interval cutle rb,image_union]
    congr 1
    have trace := C.editedSource_cut_interval active.1 active.2 (v:=1) le_rfl
    simpa [cutTime] using! trace
  have retRay : edge C.crossingPoint (K.curve E.b) '' Icc (C.radius/(1-C.w)) 1 =
      edge (K.curve E.a) (K.curve E.b) '' Icc (C.w+C.radius) 1 := by
    rw [show C.crossingPoint=edge (K.curve E.a) (K.curve E.b) C.w from C.crossing]
    exact right_ray_image _ _ (sub_pos.mpr hw.2) rw.le
  have srcRay : edge C.crossingPoint (K.curve (E.D.cut C.i).2) '' Icc (C.radius/(1-C.v)) 1 =
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc (C.v+C.radius) 1 :=
    right_ray_image _ _ (sub_pos.mpr hv.2) rv.le
  have retFoot : edge C.crossingPoint (K.curve E.b) (C.radius/(1-C.w)) =
      edge (K.curve E.a) (K.curve E.b) (C.w+C.radius) := by
    rw [show C.crossingPoint=edge (K.curve E.a) (K.curve E.b) C.w from C.crossing]
    exact (right_foot_on_ray _ _ (sub_pos.mpr hw.2).ne').symm
  have srcFoot : edge C.crossingPoint (K.curve (E.D.cut C.i).2) (C.radius/(1-C.v)) =
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) (C.v+C.radius) :=
    (right_foot_on_ray _ _ (sub_pos.mpr hv.2).ne').symm
  rw [C.central_component_formula affine true,split,rf,rr,edge_time_range,
    asymmetricCorner_trace α β,retRay,srcRay,retFoot,srcFoot,
    reversed_edge_image (edge (K.curve E.a) (K.curve E.b) (C.w+C.radius))]
  change ((_ ∪ _) ∪ edge (K.curve E.a) (K.curve E.b) '' Icc (C.movingMark E.b (face true)) 1) ∪ _ = _
  rw [rr]
  ac_rfl

end MarkedCrossingChart
end
end Trefoil.Tangle
