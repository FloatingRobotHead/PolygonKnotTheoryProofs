import TrexagonCompat
import FocusPhysicalCentralCaps
import FocusPhysicalCornerProfiles
import FocusCasesEventLabels

noncomputable section
namespace Trefoil.Tangle
open Set Filter
open scoped Topology

private theorem edge_interval (A B : Space) {l r : ℝ} (lr : l≤r) :
    edge A B '' Icc l r=segment ℝ (edge A B l) (edge A B r) := by
  have line : (AffineMap.lineMap A B : ℝ → Space)=edge A B := by
    funext u
    exact AffineMap.lineMap_apply_module A B u
  rw [←line,←segment_eq_Icc lr]
  exact image_segment ℝ (AffineMap.lineMap A B : ℝ →ᵃ[ℝ] Space) l r

private theorem edge_reverse_full (A B : Space) :
    edge A B '' Icc 0 1=edge B A '' Icc 0 1 := by
  rw [edge_interval A B zero_le_one,edge_interval B A zero_le_one]
  simpa [edge] using! segment_symm ℝ A B

private theorem radial_left_foot (A B : Space) {v ρ : ℝ} (vn : v≠0) :
    edge (edge A B v) A (ρ/v)=edge A B (v-ρ) := by
  have coef : (1-ρ/v)*v=v-ρ := by field_simp
  calc edge (edge A B v) A (ρ/v)=edge A B ((1-ρ/v)*v) := by dsimp [edge]; module
       _ = _ := by rw [coef]

private theorem radial_right_foot (A B : Space) {v ρ : ℝ} (vn : 1-v≠0) :
    edge (edge A B v) B (ρ/(1-v))=edge A B (v+ρ) := by
  have coef : v+(1-v)*(ρ/(1-v))=v+ρ := by rw [mul_div_cancel₀ _ vn]
  calc edge (edge A B v) B (ρ/(1-v))=edge A B (v+(1-v)*(ρ/(1-v))) := by dsimp [edge]; module
       _ = _ := by rw [coef]

private theorem radial_left_tail (A B : Space) {v ρ : ℝ}
    (rp : 0<ρ) (rv : ρ<v) :
    edge A B '' Icc 0 (v-ρ)=edge (edge A B v) A '' Icc (ρ/v) 1 := by
  have vp := rp.trans rv
  rw [edge_interval A B (sub_nonneg.mpr rv.le),
    edge_interval (edge A B v) A ((div_lt_one vp).mpr rv).le,
    radial_left_foot A B vp.ne']
  simpa [edge] using! segment_symm ℝ A (edge A B (v-ρ))

private theorem radial_right_tail (A B : Space) {v ρ : ℝ}
    (rp : 0<ρ) (vr : v+ρ<1) :
    edge A B '' Icc (v+ρ) 1=edge (edge A B v) B '' Icc (ρ/(1-v)) 1 := by
  have vp : 0<1-v := by linarith
  rw [edge_interval A B vr.le,
    edge_interval (edge A B v) B ((div_lt_one vp).mpr (by linarith)).le,
    radial_right_foot A B vp.ne']
  simp [edge]

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

theorem central_trace_fraction_bounds :
    0<C.radius ∧ C.radius<C.v ∧ C.v+C.radius<1 ∧
      C.radius<C.w ∧ C.w+C.radius<1 := by
  have low := C.marks.self_of_nhds (1:Time)
  have high := C.marks.self_of_nhds (0:Time)
  norm_num [C.atEvent.2.1,C.atEvent.2.2] at low high
  exact ⟨C.positive,by linarith [low.1.1],high.1.2,
    by linarith [low.2.1.1],high.2.1.2⟩

theorem central_ray_fractions :
    C.radius/C.w∈Ioo (0:ℝ) 1 ∧ C.radius/C.v∈Ioo (0:ℝ) 1 ∧
      C.radius/(1-C.w)∈Ioo (0:ℝ) 1 ∧ C.radius/(1-C.v)∈Ioo (0:ℝ) 1 := by
  obtain ⟨rp,rv,vr,rw,wr⟩ := C.central_trace_fraction_bounds
  have vp := rp.trans rv
  have wp := rp.trans rw
  have vp' : 0<1-C.v := by linarith
  have wp' : 0<1-C.w := by linarith
  exact ⟨⟨div_pos rp wp,(div_lt_one wp).mpr rw⟩,
    ⟨div_pos rp vp,(div_lt_one vp).mpr rv⟩,
    ⟨div_pos rp wp',(div_lt_one wp').mpr (by linarith)⟩,
    ⟨div_pos rp vp',(div_lt_one vp').mpr (by linarith)⟩⟩

private theorem cutTime_interval {u v : ℝ} (uv : u≤v) :
    C.cutTime '' Icc u v=Icc (C.cutTime u) (C.cutTime v) := by
  apply Subset.antisymm C.cutTime_strict.monotone.image_Icc_subset
  exact intermediate_value_Icc uv (show ContinuousOn C.cutTime (Icc u v) by
    unfold cutTime; fun_prop)

private theorem editedSource_active_interval {u v : ℝ}
    (up : 0≤u) (uv : u≤v) (v1 : v≤1) :
    E.D.editedSource '' Icc (C.cutTime u) (C.cutTime v)=
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc u v := by
  rw [←C.cutTime_interval uv,image_image]
  apply image_congr
  intro t ht
  exact C.cutTime_point ⟨up.trans ht.1,ht.2.trans v1⟩

private theorem early_source_tail {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    E.D.editedSource '' Icc E.a (C.cutTime u)=
      E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
        edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc 0 u := by
  have al := (E.D.order C.i C.site).1.le
  have lu : (E.D.cut C.i).1≤C.cutTime u := by
    simpa [cutTime] using! C.cutTime_strict.monotone hu.1
  rw [←Icc_union_Icc_eq_Icc al lu,image_union]
  congr 1
  have h := C.editedSource_active_interval (u := 0) le_rfl hu.1 hu.2
  simpa [cutTime] using! h

private theorem late_source_tail {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    E.D.editedSource '' Icc (C.cutTime u) E.b=
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc u 1 ∪
        E.D.editedSource '' Icc (E.D.cut C.i).2 E.b := by
  have rb : (E.D.cut C.i).2≤E.b :=
    (E.D.order C.i C.site).2.2.2.le.trans (E.times.2.1.trans E.times.2.2.1).le
  have ur : C.cutTime u≤(E.D.cut C.i).2 := by
    simpa [cutTime] using! C.cutTime_strict.monotone hu.2
  rw [←Icc_union_Icc_eq_Icc ur rb,image_union]
  congr 1
  have h := C.editedSource_active_interval hu.1 hu.2 (v := 1) le_rfl
  simpa [cutTime] using! h

private theorem central_cap_range
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u : ℝ)) (e : Bool) :
    range (C.endCap E.b (face e))=
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,u.2,(caps e u).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,caps e ⟨u,hu⟩⟩

theorem central_componentTrace_early
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u : ℝ)) :
    C.componentTrace E.b false=
      E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
        unequalTruncatedCorner
          (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v)
          (K.curve E.a) (K.curve (E.D.cut C.i).1)
          (C.radius/C.w) (C.radius/C.v) := by
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  obtain ⟨rp,rv,vr,rw,wr⟩ := C.central_trace_fraction_bounds
  have vp := rp.trans rv
  have wp := rp.trans rw
  have vlo : C.v-C.radius∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have sourceFoot : C.sourceFoot E.b false=C.cutTime (C.v-C.radius) := by
    norm_num [MarkedCrossingChart.sourceFoot,fixedMark,face,C.atEvent.2.1,sub_eq_add_neg]
  have returnFoot : C.returnFoot E.b false=C.w-C.radius := by
    norm_num [MarkedCrossingChart.returnFoot,movingMark,face,C.atEvent.2.2,sub_eq_add_neg]
  have sp : E.D.editedSource (C.sourceFoot E.b false)=edge X P (C.radius/C.v) := by
    rw [sourceFoot,C.cutTime_point vlo]
    exact (radial_left_foot P Q vp.ne').symm
  have rt : edge A B (C.returnFoot E.b false)=edge X A (C.radius/C.w) := by
    rw [returnFoot,show X=edge A B C.w from C.crossing]
    exact (radial_left_foot A B wp.ne').symm
  have left : edge P Q '' Icc 0 (C.v-C.radius)=edge X P '' Icc (C.radius/C.v) 1 :=
    radial_left_tail P Q rp rv
  have returning : edge A B '' Icc 0 (C.w-C.radius)=edge X A '' Icc (C.radius/C.w) 1 := by
    rw [show X=edge A B C.w from C.crossing]
    exact radial_left_tail A B rp rw
  have cap := C.central_cap_range caps false
  rw [sp,rt,edge_reverse_full] at cap
  change ((E.D.editedSource '' Icc E.a (C.sourceFoot E.b false) ∪
    edge A B '' Icc 0 (C.returnFoot E.b false)) ∪ range (C.endCap E.b (face false))) = _
  rw [sourceFoot,returnFoot,C.early_source_tail vlo,left,returning,cap]
  change ((E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪ _) ∪ _) ∪ _ =
    E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪ unequalTruncatedCorner X A P _ _
  unfold unequalTruncatedCorner
  ac_rfl

theorem central_componentTrace_late
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u : ℝ)) :
    C.componentTrace E.b true=
      E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪
        unequalTruncatedCorner
          (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v)
          (K.curve E.b) (K.curve (E.D.cut C.i).2)
          (C.radius/(1-C.w)) (C.radius/(1-C.v)) := by
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  obtain ⟨rp,rv,vr,rw,wr⟩ := C.central_trace_fraction_bounds
  have vp : 0<1-C.v := by linarith
  have wp : 0<1-C.w := by linarith
  have vhi : C.v+C.radius∈Icc (0:ℝ) 1 := ⟨by linarith,vr.le⟩
  have sourceFoot : C.sourceFoot E.b true=C.cutTime (C.v+C.radius) := by
    simp [MarkedCrossingChart.sourceFoot,fixedMark,face,C.atEvent.2.1]
  have returnFoot : C.returnFoot E.b true=C.w+C.radius := by
    simp [MarkedCrossingChart.returnFoot,movingMark,face,C.atEvent.2.2]
  have sp : E.D.editedSource (C.sourceFoot E.b true)=edge X Q (C.radius/(1-C.v)) := by
    rw [sourceFoot,C.cutTime_point vhi]
    exact (radial_right_foot P Q vp.ne').symm
  have rt : edge A B (C.returnFoot E.b true)=edge X B (C.radius/(1-C.w)) := by
    rw [returnFoot,show X=edge A B C.w from C.crossing]
    exact (radial_right_foot A B wp.ne').symm
  have right : edge P Q '' Icc (C.v+C.radius) 1=edge X Q '' Icc (C.radius/(1-C.v)) 1 :=
    radial_right_tail P Q rp vr
  have returning : edge A B '' Icc (C.w+C.radius) 1=edge X B '' Icc (C.radius/(1-C.w)) 1 := by
    rw [show X=edge A B C.w from C.crossing]
    exact radial_right_tail A B rp wr
  have cap := C.central_cap_range caps true
  rw [sp,rt,edge_reverse_full] at cap
  change ((E.D.editedSource '' Icc (C.sourceFoot E.b true) E.b ∪
    edge A B '' Icc (C.returnFoot E.b true) 1) ∪ range (C.endCap E.b (face true))) = _
  rw [sourceFoot,returnFoot,C.late_source_tail vhi,right,returning,cap]
  change ((_ ∪ E.D.editedSource '' Icc (E.D.cut C.i).2 E.b) ∪ _) ∪ _ =
    E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪ unequalTruncatedCorner X B Q _ _
  unfold unequalTruncatedCorner
  ac_rfl

noncomputable def centralLowerFraction : ℝ :=
  min (min (C.radius/C.w) (C.radius/C.v))
    (min (C.radius/(1-C.w)) (C.radius/(1-C.v)))

noncomputable def centralUpperFraction : ℝ :=
  max (max (C.radius/C.w) (C.radius/C.v))
    (max (C.radius/(1-C.w)) (C.radius/(1-C.v)))

theorem central_fraction_interval :
    0<C.centralLowerFraction ∧ C.centralLowerFraction≤C.centralUpperFraction ∧
      C.centralUpperFraction<1 := by
  obtain ⟨a,b,c,d⟩ := C.central_ray_fractions
  refine ⟨lt_min (lt_min a.1 b.1) (lt_min c.1 d.1),?_,
    max_lt (max_lt a.2 b.2) (max_lt c.2 d.2)⟩
  exact ((min_le_left _ _).trans (min_le_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

noncomputable def centralEditedExterior : Set Space :=
  E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
    E.D.editedSource '' Icc (E.D.cut C.i).2 E.b

noncomputable def centralBalancedTrace (u : ℝ) (e : Bool) : Set Space :=
  (if e then E.D.editedSource '' Icc (E.D.cut C.i).2 E.b
    else E.D.editedSource '' Icc E.a (E.D.cut C.i).1) ∪
    cornerArc (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v)
      (if e then K.curve E.b else K.curve E.a)
      (if e then K.curve (E.D.cut C.i).2 else K.curve (E.D.cut C.i).1)
      u '' Icc (-1:ℝ) 1

theorem centralEditedExterior_isCompact : IsCompact C.centralEditedExterior :=
  (isCompact_Icc.image E.D.editedSource_continuous).union
    (isCompact_Icc.image E.D.editedSource_continuous)

theorem central_endpoints_in_exterior :
    ({K.curve E.a,K.curve E.b,K.curve (E.D.cut C.i).1,K.curve (E.D.cut C.i).2} : Set Space) ⊆
      C.centralEditedExterior := by
  have order := E.D.order C.i C.site
  have rb : (E.D.cut C.i).2≤E.b := order.2.2.2.le.trans (E.times.2.1.trans E.times.2.2.1).le
  have inLR : E.b∈Icc E.L E.R := ⟨(E.times.2.1.trans E.times.2.2.1).le,
    (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have endpoints := E.D.editedSource_endpoints inLR
  have atL : E.D.editedSource (E.D.cut C.i).1=K.curve (E.D.cut C.i).1 := by
    simpa [cutTime,edge] using! C.cutTime_point (u := 0) ⟨le_rfl,zero_le_one⟩
  have atR : E.D.editedSource (E.D.cut C.i).2=K.curve (E.D.cut C.i).2 := by
    simpa [cutTime,edge] using! C.cutTime_point (u := 1) ⟨zero_le_one,le_rfl⟩
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨E.a,⟨le_rfl,order.1.le⟩,endpoints.1⟩
  · exact Or.inr ⟨E.b,⟨rb,le_rfl⟩,endpoints.2⟩
  · exact Or.inl ⟨(E.D.cut C.i).1,⟨order.1.le,le_rfl⟩,atL⟩
  · exact Or.inr ⟨(E.D.cut C.i).2,⟨le_rfl,rb⟩,atR⟩

theorem central_smoothing_to_balanced
    (caps : ∀ (e : Bool) (t : Time), C.endCap E.b (face e) t =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (t : ℝ))
    {u : ℝ} (high : C.centralUpperFraction≤u) {R : Set Space}
    (closed : IsClosed R) (exterior : C.centralEditedExterior⊆R)
    (clear : let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u) R) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x∈R → H t x=x) ∧
      (∀ t x, x∈({K.curve E.a,K.curve E.b,K.curve (E.D.cut C.i).1,K.curve (E.D.cut C.i).2} : Set Space) →
        H t x=x) ∧
      (∀ e, H 1 '' C.componentTrace E.b e=C.centralBalancedTrace u e) := by
  have fractions := C.central_ray_fractions
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have inLR : E.b∈Icc E.L E.R := ⟨(E.times.2.1.trans E.times.2.2.1).le,
    (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have independent := E.D.transverse C.i C.site E.b ⟨inLR,C.v,hv,C.w,hw,C.crossing⟩
  obtain ⟨H,cont,inv,start,fixed,early,late⟩ := two_unequal_caps_relative_motion
    (K.curve E.a) (K.curve E.b) (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
    (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v) (deriv K.curve E.b)
    hw hv C.crossing rfl independent fractions.1 fractions.2.1 fractions.2.2.1 fractions.2.2.2
    C.central_fraction_interval.1 le_rfl high closed clear
  have fixedSet (S : Set Space) (subset : S⊆C.centralEditedExterior) : H 1 '' S=S := by
    simpa using! (image_congr (g := id) (fun x hx => fixed 1 x (exterior (subset hx))) : H 1 '' S=id '' S)
  refine ⟨H,cont,inv,start,fixed,
    fun t x hx => fixed t x (exterior (C.central_endpoints_in_exterior hx)),?_⟩
  intro e
  cases e
  · rw [C.central_componentTrace_early caps,image_union,
      fixedSet _ subset_union_left,early]
    rfl
  · rw [C.central_componentTrace_late caps,image_union,
      fixedSet _ subset_union_right,late]
    rfl

end MarkedCrossingChart
end Trefoil.Tangle
