import TrexagonCompat
import RegularSourceGraphs

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology

noncomputable section

theorem monotone_interval_parameterization (f : ℝ → ℝ) {l r : ℝ}
    (lr : l < r) (cont : ContinuousOn f (Icc l r))
    (mono : StrictMonoOn f (Icc l r)) :
    ∃ parameter : Time ≃ₜ Icc l r,
      (parameter 0).val=l ∧ (parameter 1).val=r ∧
      ∀ z : Time, f (parameter z) = f l+(f r-f l)*z.val := by
  have left : l ∈ Icc l r := left_mem_Icc.mpr lr.le
  have right : r ∈ Icc l r := right_mem_Icc.mpr lr.le
  have gap : 0 < f r-f l := sub_pos.mpr (mono left right lr)
  let w (s : ℝ) := (f s-f l)/(f r-f l)
  have atLeft : w l=0 := by simp [w]
  have atRight : w r=1 := by simp [w,gap.ne']
  have increasing : StrictMonoOn w (Icc l r) := by
    intro s hs t ht st
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mono hs ht st) _) gap
  have cw : ContinuousOn w (Icc l r) :=
    (cont.sub continuousOn_const).div_const _
  let F (s : Icc l r) : Time := ⟨w s,
    atLeft ▸ increasing.monotoneOn left s.property s.property.1,
    atRight ▸ increasing.monotoneOn s.property right s.property.2⟩
  have sur : Function.Surjective F := by
    intro z
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc lr.le cw
      (show z.val ∈ Icc (w l) (w r) by rw [atLeft,atRight]; exact z.property)
    exact ⟨⟨s,hs⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective F ⟨fun s t h => Subtype.ext
    (increasing.injOn s.property t.property (congrArg Subtype.val h)),sur⟩
  have ce : Continuous e := cw.restrict.subtype_mk _
  let E := ce.homeoOfEquivCompactToT2
  have EL : E ⟨l,left⟩=0 := Subtype.ext atLeft
  have ER : E ⟨r,right⟩=1 := Subtype.ext atRight
  refine ⟨E.symm,?_,?_,?_⟩
  · have h := congrArg E.symm EL
    simpa using! (congrArg Subtype.val h).symm
  · have h := congrArg E.symm ER
    simpa using! (congrArg Subtype.val h).symm
  · intro z
    have h := congrArg Subtype.val (E.apply_symm_apply z)
    change (f (E.symm z)-f l)/(f r-f l)=z.val at h
    have eq := (div_eq_iff gap.ne').mp h
    linarith

theorem linear_coordinate_parameterization (K : AnalyticKnot)
    (H : Space →L[ℝ] ℝ) {i ε : ℝ}
    (transverse : H (deriv K.curve i) ≠ 0) (hε : 0 < ε) :
    ∃ (l r : ℝ) (parameter : Time ≃ₜ Icc l r),
      i-ε < l ∧ l < i ∧ i < r ∧ r < i+ε ∧
      (parameter 0).val=l ∧ (parameter 1).val=r ∧
      ∀ z : Time, H (K.curve (parameter z)) =
        H (K.curve l)+(H (K.curve r)-H (K.curve l))*z.val := by
  let v := H (deriv K.curve i)
  let f (s : ℝ) := v*H (K.curve s)
  have A (s : ℝ) : AnalyticAt ℝ f s :=
    analyticAt_const.mul ((H.analyticAt _).comp (K.analytic s trivial))
  have derivative : 0 < deriv f i := by
    have d : HasDerivAt f (v*H (deriv K.curve i)) i :=
      (H.hasFDerivAt.comp_hasDerivAt i
        (K.analytic i trivial).differentiableAt.hasDerivAt).const_mul v
    rw [d.deriv]
    exact mul_self_pos.mpr transverse
  obtain ⟨δ,hδ,positive⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt (A i).deriv.continuousAt derivative)
  let radius := min (δ/2) (ε/2)
  have hp : 0 < radius := lt_min (half_pos hδ) (half_pos hε)
  have hd : radius < δ := (min_le_left ..).trans_lt (half_lt_self hδ)
  have he : radius < ε := (min_le_right ..).trans_lt (half_lt_self hε)
  have mono : StrictMonoOn f (Icc (i-radius) (i+radius)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun s _ => (A s).continuousAt.continuousWithinAt)
    intro s hs
    have h := interior_subset hs
    apply positive
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2]
  obtain ⟨parameter,left,right,coord⟩ := monotone_interval_parameterization f
    (by linarith : i-radius < i+radius)
    (fun s _ => (A s).continuousAt.continuousWithinAt) mono
  refine ⟨i-radius,i+radius,parameter,by linarith,by linarith,by linarith,
    by linarith,left,right,?_⟩
  intro z
  have eq := coord z
  dsimp [f] at eq
  apply mul_left_cancel₀ transverse
  dsimp [v] at eq ⊢
  nlinarith [eq]

end
end Trefoil.Cone
