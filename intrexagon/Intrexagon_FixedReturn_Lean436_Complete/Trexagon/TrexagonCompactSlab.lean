import TrexagonCompat
import TrexagonDirectSlabTrace
import Mathlib.Topology.Separation.Hausdorff

namespace Trefoil.DirectSlab
open Set
noncomputable section

variable {X : Type*} [TopologicalSpace X] {a b : ℝ}

theorem graph_of_unique_fibers (chart : Cylinder ≃ₜ X) {S : Set X} (compact : IsCompact S)
    (fiber : ∀ h : Icc a b, ∃! z : ℂ, chart ((h : ℝ),z) ∈ S) :
    ∃ f : C(Icc a b,ℂ),
      (∀ h z, chart ((h : Icc a b),z) ∈ S ↔ z = f h) ∧
      chart '' strand f = S ∩ {x | (chart.symm x).1 ∈ Icc a b} := by
  classical
  let K := S ∩ {x | (chart.symm x).1 ∈ Icc a b}
  have cc : IsCompact K := compact.inter_right
    (isClosed_Icc.preimage (continuous_fst.comp chart.symm.continuous))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cc
  let height (x : K) : Icc a b := ⟨(chart.symm x.val).1,x.property.2⟩
  have ch : Continuous height := ((continuous_fst.comp chart.symm.continuous).comp
    continuous_subtype_val).subtype_mk _
  have hit (h : Icc a b) (x : K) (eq : height x = h) :
      chart ((h:ℝ),(chart.symm x.val).2) ∈ S := by
    have e : (chart.symm x.val).1 = (h:ℝ) := congrArg Subtype.val eq
    rw [← e, Prod.mk.eta,chart.apply_symm_apply]
    exact x.property.1
  have bij : Function.Bijective height := by
    constructor
    · intro x y eq
      apply Subtype.ext
      apply chart.symm.injective
      apply Prod.ext (congrArg Subtype.val eq)
      exact (fiber (height y)).unique (hit _ x eq) (hit _ y rfl)
    · intro h
      obtain ⟨z,hz,_⟩ := fiber h
      exact ⟨⟨chart ((h:ℝ),z),hz,by simpa only [mem_setOf_eq, chart.symm_apply_apply] using! h.property⟩,Subtype.ext (by simp [height])⟩
  let e := Equiv.ofBijective height bij
  have hc : Continuous e := ch
  let E := hc.homeoOfEquivCompactToT2
  let f (h : Icc a b) := (chart.symm (E.symm h).val).2
  have selected (h : Icc a b) : chart ((h:ℝ),f h) ∈ S :=
    hit h (E.symm h) (E.apply_symm_apply h)
  have iff_mem (h : Icc a b) (z : ℂ) :
      chart ((h:ℝ),z) ∈ S ↔ z = f h :=
    ⟨fun hz => (fiber h).unique hz (selected h),fun eq => eq ▸ selected h⟩
  let curve : C(Icc a b,ℂ) := ⟨f,continuous_snd.comp (chart.symm.continuous.comp
    (continuous_subtype_val.comp E.symm.continuous))⟩
  refine ⟨curve,iff_mem,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨selected h,by simpa only [mem_setOf_eq, chart.symm_apply_apply] using! h.property⟩
  · rintro ⟨hx,hh⟩
    let h : Icc a b := ⟨(chart.symm x).1,hh⟩
    have coord : chart ((h:ℝ),(chart.symm x).2) = x := chart.apply_symm_apply _
    have hz := (iff_mem h _).mp (coord ▸ hx)
    exact ⟨_,⟨h,rfl⟩,by change chart ((h:ℝ),f h) = x; rw [← hz]; exact coord⟩

theorem compact_trace_comparison (chart : Cylinder ≃ₜ Space) {a b : ℝ} (ab : a ≤ b) {R U V : Set Space}
    (compactR : IsCompact R) (compactU : IsCompact U) (compactV : IsCompact V)
    (fiberR : ∀ h : Icc a b, ∃! z : ℂ, chart ((h:ℝ),z) ∈ R)
    (fiberU : ∀ h : Icc a b, ∃! z : ℂ, chart ((h:ℝ),z) ∈ U)
    (fiberV : ∀ h : Icc a b, ∃! z : ℂ, chart ((h:ℝ),z) ∈ V)
    (apart : ∀ x ∈ R, (chart.symm x).1 ∈ Icc a b → x ∉ U ∪ V)
    (same : ∀ x, (chart.symm x).1 ∉ Ioo a b → (x ∈ U ↔ x ∈ V)) :
    AmbientIsotopic (R ∪ U) (R ∪ V) := by
  obtain ⟨p,ip,gp⟩ := graph_of_unique_fibers chart compactR fiberR
  obtain ⟨u,iu,gu⟩ := graph_of_unique_fibers chart compactU fiberU
  obtain ⟨v,iv,gv⟩ := graph_of_unique_fibers chart compactV fiberV
  have dis (h : Icc a b) : u h ≠ p h ∧ v h ≠ p h := by
    have no := apart _ ((ip h _).mpr rfl)
      (by simpa only [chart.symm_apply_apply] using! h.property)
    exact ⟨fun eq => no (Or.inl ((iu h _).mpr eq.symm)),
      fun eq => no (Or.inr ((iv h _).mpr eq.symm))⟩
  have ends (h : Icc a b) (e : (h:ℝ) = a ∨ (h:ℝ) = b) : u h = v h := by
    have outside : (h:ℝ) ∉ Ioo a b := by
      intro hh
      exact e.elim (fun eq => (ne_of_gt hh.1) eq) (fun eq => (ne_of_lt hh.2) eq)
    exact (iv h _).mp ((same _ (by simpa only [chart.symm_apply_apply] using! outside)).mp
      ((iu h _).mpr rfl))
  let E := (R ∪ U) ∩ {x | (chart.symm x).1 ∉ Ioo a b}
  have out (x : Cylinder) (hx : x ∈ chart.symm '' E) : x.1 ∉ Ioo a b := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact hy.2
  have first : R ∪ U = E ∪ chart '' strand p ∪ chart '' strand u := by
    rw [gp,gu]
    ext x
    simp only [E,mem_union,mem_inter_iff,mem_setOf_eq]
    by_cases hx : (chart.symm x).1 ∈ Ioo a b
    · have closed := Ioo_subset_Icc_self hx
      tauto
    · tauto
  have second : R ∪ V = E ∪ chart '' strand p ∪ chart '' strand v := by
    rw [gp,gv]
    ext x
    simp only [E,mem_union,mem_inter_iff,mem_setOf_eq]
    by_cases hx : (chart.symm x).1 ∈ Ioo a b
    · have closed := Ioo_subset_Icc_self hx
      tauto
    · have outside := same x hx
      tauto

  apply ambient_switch_in_chart ab chart.symm p u v
    (fun h => (dis h).1) (fun h => (dis h).2)
    (ends _ (Or.inl rfl)) (ends _ (Or.inr rfl)) (chart.symm '' E) out
  · conv_lhs => rw [first]
    simp [image_union,image_image,Function.comp_def]
  · conv_lhs => rw [second]
    simp [image_union,image_image,Function.comp_def]

end
end Trefoil.DirectSlab
