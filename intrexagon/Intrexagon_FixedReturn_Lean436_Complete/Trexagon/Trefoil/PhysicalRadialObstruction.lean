import TrexagonCompat
import Trefoil.PhysicalCrossingConvexHulls
import Trefoil.RadialSeparatingSphere

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
local instance : Fact (0<(3:ℝ)) := ⟨by norm_num⟩
noncomputable section
open private linear_part_of_box from Trefoil.PhysicalCrossingConvexHulls

noncomputable def cutRailTip {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E) (e : Bool) :=
  C.box E.b ((MarkedCrossingChart.face e).val,0)

private theorem tip_mem {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E) (e : Bool) :
    cutRailTip C e∈C.componentTrace E.b e := .inr ⟨0,by simp [cutRailTip,MarkedCrossingChart.endCap]⟩

theorem crossing_of_clear_component_cone {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (e : Bool) (clear : ∀ x∈C.componentTrace E.b e, ∀ u∈Icc (0:ℝ) 1,
      edge (cutRailTip C e) x u ∉ C.componentTrace E.b (!e)) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  let o := cutRailTip C e
  let shift := Homeomorph.subRight o
  let S := shift '' C.componentTrace E.b e
  let T := shift '' C.componentTrace E.b (!e)
  have compact (j : Bool) : IsCompact (C.componentTrace E.b j) := by
    obtain ⟨embed,trace⟩ := C.smoothingCircles_trace.self_of_nhds.1 j
    exact trace ▸ isCompact_range embed.continuous
  have zero : (0:Space)∈S := ⟨o,tip_mem C e,sub_self _⟩
  have dis : Disjoint (radial S) T := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨u,_⟩,⟨hu,⟨x,hx,rfl⟩⟩,rfl⟩ ⟨y,hy,eq⟩
    apply clear x hx u hu
    have eq' : y-o=u • (x-o) := eq
    have same : edge o x u=y := by unfold edge; rw [←sub_add_cancel y o,eq']; module
    exact same ▸ hy
  obtain ⟨H,inside,outside,hz,hom,smooth⟩ := sphere_of_clear_radial_contraction
    ((compact e).image shift.continuous) ((compact (!e)).image shift.continuous) zero dis
  obtain ⟨V,lin⟩ := linear_part_of_box _ aff
  let i := (MarkedCrossingChart.face e).val
  let j := (MarkedCrossingChart.face (!e)).val
  let v := V ((j-i,0) : ℝ × ℂ)
  let U := V.toHomeomorph.trans (Homeomorph.subRight (V (i,0)))
  let A := U.trans H
  have eq (x : Space) : U ((C.box E.b).symm x)=shift x := by
    change V ((C.box E.b).symm x)-V (i,0)=x-C.box E.b (i,0)
    rw [lin,lin,(C.box E.b).apply_symm_apply]; abel
  have low (x) (hx : x∈C.componentTrace E.b e) : ‖A ((C.box E.b).symm x)‖<1 := by
    change ‖H (U _)‖<1; rw [eq]; exact mem_ball_zero_iff.mp (inside (mem_image_of_mem shift hx))
  have high (x) (hx : x∈C.componentTrace E.b (!e)) : 1<‖A ((C.box E.b).symm x)‖ := by
    change 1<‖H (U _)‖; rw [eq]; exact lt_of_not_ge (fun h => outside (mem_image_of_mem shift hx) (mem_closedBall_zero_iff.mpr h))
  have ji : j-i≠0 := by cases e <;> norm_num [i,j,MarkedCrossingChart.face]
  let g (s : ℝ) := (s-i)/(j-i)
  have along (s : ℝ) : U (s,0)=g s • v := by
    change V (s,0)-V (i,0)=_ • V (j-i,0)
    rw [←map_sub,←map_smul]
    apply congrArg V
    apply Prod.ext
    · change s-i=g s*(j-i); exact (div_mul_cancel₀ _ ji).symm
    · simp
  have un : U (j,0)=v := by rw [along]; simp [g,ji]
  let k := ‖H v‖
  have big : 1<k := by
    have h := high _ (tip_mem C (!e))
    change 1<‖H (U ((C.box E.b).symm (C.box E.b (j,0))))‖ at h
    rwa [(C.box E.b).symm_apply_apply,un] at h
  have kp := zero_lt_one.trans big
  have val (s : ℝ) (h : 0≤g s) : ‖A (s,0)‖=g s*k := by
    change ‖H (U _)‖=_; rw [along]
    rcases h.eq_or_lt with h|h
    · rw [←h,zero_smul,hz,norm_zero,zero_mul]
    · rw [hom _ _ h,norm_smul,Real.norm_of_nonneg h.le]
  let c := i+(j-i)/k
  have gc : g c=1/k := by dsimp [g,c]; field_simp [ji,kp.ne'] <;> ring
  have ci : c∈Ioo (0:ℝ) 1 := by
    have inv : 1/k<1 := (div_lt_one kp).mpr big
    have ip := one_div_pos.mpr kp
    cases e <;> simp only [c,i,j,MarkedCrossingChart.face,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,Set.Icc.coe_zero,Set.Icc.coe_one,sub_zero,zero_sub,zero_add,neg_div] <;> constructor <;> linarith
  have cover (z : Time) : 0≤g z.val := by
    cases e <;> simp [g,i,j,MarkedCrossingChart.face] <;> linarith [z.property.1,z.property.2]
  have uniq (z : Time) : ‖A (z.val,0)‖=1 ↔ z.val=c := by
    rw [val z (cover z)]
    change (z.val-i)/(j-i)*k=1 ↔ z.val=i+(j-i)/k
    constructor <;> intro h <;> field_simp [ji,kp.ne'] at h ⊢ <;> linarith
  have uc : U (c,0)≠0 := by
    intro zero
    have root := (uniq ⟨c,Ioo_subset_Icc_self ci⟩).mpr rfl
    change ‖H (U (c,0))‖=1 at root
    simp [zero,hz] at root
  have reg : ContDiffAt ℝ 1 (fun p => ‖A p‖) (c,0) :=
    (smooth _ uc).comp _ (V.contDiff.contDiffAt.sub contDiffAt_const)
  have deriv := reg.hasStrictFDerivAt_fderiv (by norm_num)
  apply crossing_of_central_rail_sphere C fan A one_pos e low high ci uniq deriv
  have path : HasDerivAt (fun s : ℝ => (s,(0:ℂ))) (1,0) c := (hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℂ))
  have posNear : ∀ᶠ s in 𝓝 c, 0<g s := by
    have cg : Continuous g := by unfold g; fun_prop
    exact cg.continuousAt.eventually (isOpen_Ioi.mem_nhds (gc ▸ one_div_pos.mpr kp))
  have linear : HasDerivAt (fun s : ℝ => g s*k) (1/(j-i)*k) c :=
    (((hasDerivAt_id c).sub_const i).div_const (j-i)).mul_const k
  have lineDer : HasDerivAt (fun s : ℝ => ‖A (s,0)‖) (1/(j-i)*k) c :=
    linear.congr_of_eventuallyEq (posNear.mono (fun s hs => val s hs.le))
  have hd : HasDerivAt (fun s : ℝ => ‖A (s,0)‖) ((fderiv ℝ (fun p => ‖A p‖) (c,0)) (1,0)) c :=
    HasFDerivAt.comp_hasDerivAt (l:=fun p => ‖A p‖) (f:=fun s : ℝ => (s,(0:ℂ))) c deriv.hasFDerivAt path
  have value := hd.unique lineDer
  exact value ▸ mul_ne_zero (one_div_ne_zero ji) kp.ne'

theorem loss_forces_two_radial_hits {K : AnalyticKnot} (E : Event K)
    (fan : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow, ∀ e : Bool,
      ∃ x∈C.componentTrace E.b e, ∃ u∈Ioo (0:ℝ) 1,
        edge (cutRailTip C e) x u ∈ C.componentTrace E.b (!e) := by
  obtain ⟨C,aff⟩ := marked_crossing_chart_affine_center E.toCrossingWindow fan
  refine ⟨C,?_⟩
  intro e
  by_contra! miss
  apply Event.no_crossing_isotopy E
  apply crossing_of_clear_component_cone C fan aff e
  intro x hx u hu
  rcases hu.1.eq_or_lt with h|h
  · rw [←h]; simp only [edge,sub_zero,one_smul,zero_smul,add_zero]
    have dis := C.componentTraces_disjoint.self_of_nhds
    cases e
    · exact Set.disjoint_left.mp dis (tip_mem C false)
    · exact Set.disjoint_left.mp dis.symm (tip_mem C true)
  rcases hu.2.eq_or_lt with v|v
  · rw [v]; simp only [edge,sub_self,zero_smul,one_smul,zero_add]
    have dis := C.componentTraces_disjoint.self_of_nhds
    cases e
    · exact Set.disjoint_left.mp dis hx
    · exact Set.disjoint_left.mp dis.symm hx
  exact miss x hx u ⟨h,v⟩

end
end Trefoil.OneHole.Extraction
