import TrexagonCompat
import Trefoil.TransverseLevel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section

theorem round_sphere_on_affine_rail (V : (ℝ × ℂ) ≃L[ℝ] Space) (o : Space) {r : ℝ}
    (rp : 0<r)
    (sides : (‖V (0,0)-o‖<r ∧ r<‖V (1,0)-o‖) ∨
      (r<‖V (0,0)-o‖ ∧ ‖V (1,0)-o‖<r)) :
    ∃ c∈Ioo (0:ℝ) 1, (∀ z : Time, ‖V (z.val,0)-o‖=r ↔ z.val=c) ∧
      ∃ L : (ℝ × ℂ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun p => ‖V p-o‖) L (c,0) ∧ L (1,0)≠0 := by
  let f (z : ℝ) := ‖V (z,0)-o‖
  have cf : Continuous f := by dsimp [f]; fun_prop
  have reach : r∈f '' Icc (0:ℝ) 1 := by
    rcases sides with h|h
    · exact intermediate_value_Icc zero_le_one cf.continuousOn ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' zero_le_one cf.continuousOn ⟨h.2.le,h.1.le⟩
  obtain ⟨c,hc,root⟩ := reach
  have ends : f 0≠r ∧ f 1≠r := sides.elim (fun h => ⟨h.1.ne,h.2.ne'⟩) (fun h => ⟨h.1.ne',h.2.ne⟩)
  have ci : c∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hc.1 (fun h => ends.1 (h.symm ▸ root)),lt_of_le_of_ne hc.2 (fun h => ends.2 (h ▸ root))⟩
  let A := V (c,0)-o
  let v := V ((1,0) : ℝ × ℂ)
  have dot : 0≤⟪v,v⟫ := real_inner_self_nonneg
  have expand (z : ℝ) : f z^2=r^2+2*(z-c)*⟪A,v⟫+(z-c)^2*⟪v,v⟫ := by
    have linear : V (z,0)-o=A+(z-c) • v := by
      have eq : ((z,0) : ℝ × ℂ)=(c,0)+(z-c) • ((1,0) : ℝ × ℂ) := by ext <;> simp
      rw [eq,map_add,map_smul]; dsimp [A,v]; abel
    have rr : ⟪A,A⟫=r^2 := by rw [real_inner_self_eq_norm_sq,←root]
    rw [show f z=‖V (z,0)-o‖ from rfl,←real_inner_self_eq_norm_sq,linear,inner_add_left,
      inner_add_right,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_comm v A,rr]
    ring
  obtain ⟨b,endpt,innerEnd⟩ : ∃ b : ℝ, (b=0 ∨ b=1) ∧ f b<r := sides.elim
    (fun h => ⟨0,.inl rfl,h.1⟩) (fun h => ⟨1,.inr rfl,h.2⟩)
  have fb : f b^2<r^2 := by nlinarith [show 0≤f b from norm_nonneg _,mul_pos (sub_pos.mpr innerEnd) (by linarith [show 0≤f b from norm_nonneg _] : 0<r+f b)]
  have slope : ⟪A,v⟫≠0 := by
    intro eq
    have ex := expand b
    rw [eq,mul_zero,add_zero] at ex
    linarith [mul_nonneg (sq_nonneg (b-c)) dot]
  have unique (z : Time) (hit : f z=r) : z.val=c := by
    by_cases hzc : z.val=c
    · exact hzc
    exfalso
    have q : (z.val-c)*(2*⟪A,v⟫+(z.val-c)*⟪v,v⟫)=0 := by
      have eq := expand z.val
      rw [hit] at eq
      linear_combination -eq
    have other := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr hzc)
    have sign : 0≤(b-c)*(b-z.val) := by
      rcases endpt with h|h
      · rw [h]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hc.1]) (by linarith [z.property.1])
      · rw [h]; exact mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr z.property.2)
    have factor : f b^2-r^2=(b-c)*(b-z.val)*⟪v,v⟫ := by
      rw [expand b]; linear_combination (b-c)*other
    linarith [mul_nonneg sign dot]
  have square := (hasStrictFDerivAt_norm_sq A).comp (c,(0:ℂ)) (V.hasStrictFDerivAt.sub_const o)
  have nz : ‖A‖^2≠0 := by rw [show ‖A‖=r from root]; positivity
  have rad := square.sqrt nz
  let L : (ℝ × ℂ) →L[ℝ] ℝ := (1/(2*‖A‖)) • (2 • innerSL ℝ A).comp V.toContinuousLinearMap
  have regular : HasStrictFDerivAt (fun y => ‖V y-o‖) L (c,0) := by
    simpa only [L,Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using! rad
  refine ⟨c,ci,fun z => ⟨unique z,fun eq => by change f z.val=r; rw [eq,root]⟩,L,regular,?_⟩
  have val : L (1,0)=(1/(2*‖A‖))*(⟪A,v⟫+⟪A,v⟫) := by simp [L,v,two_smul,mul_add]
  rw [val,show ‖A‖=r from root]
  exact mul_ne_zero (by positivity) (fun h => slope (by linarith))

end
end Trefoil.Tangle
