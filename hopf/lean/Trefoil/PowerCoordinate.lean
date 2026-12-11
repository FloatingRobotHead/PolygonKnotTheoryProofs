import TrexagonCompat
import Trefoil.RadialJet
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Trefoil
open Set Filter
open scoped Topology

structure PowerCoordinate (f : ℝ → ℝ) (b : ℝ) where
  degree : ℕ
  positive : 0<degree
  chart : OpenPartialHomeomorph ℝ ℝ
  inside : b∈chart.source
  center : chart b=0
  analytic : AnalyticAt ℝ chart b
  inverseAnalytic : AnalyticAt ℝ chart.symm 0
  value : ∀ᶠ s in 𝓝 b, |f s-f b|=|chart s|^degree

theorem power_coordinate_exists {f : ℝ → ℝ} {b : ℝ} (af : AnalyticAt ℝ f b)
    (changing : ¬∀ᶠ t in 𝓝 b, f t=f b) : Nonempty (PowerCoordinate f b) := by
  let k (s : ℝ) := f s-f b
  have ak : AnalyticAt ℝ k b := af.sub analyticAt_const
  obtain ⟨n,g,ag,gn,fac⟩ := ak.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (fun h => changing (h.mono fun _ eq => sub_eq_zero.mp eq))
  have positive : 0<n := by
    apply Nat.pos_of_ne_zero
    intro zero
    subst n
    have e := fac.self_of_nhds
    simp [k] at e;exact gn e.symm
  let h (s : ℝ) := if 0<g b then g s else -g s
  have ah : AnalyticAt ℝ h b := by dsimp [h];split_ifs <;> first | exact ag | exact ag.neg
  have pos : 0<h b := by
    dsimp [h];split_ifs with H
    · exact H
    · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) gn)
  have agree : ∀ᶠ s in 𝓝 b, h s=|g s| := by
    filter_upwards [continuousAt_const.eventually_lt ah.continuousAt pos] with s hs
    dsimp [h] at hs ⊢; split_ifs at hs ⊢ <;> simp_all [abs_of_pos,abs_of_neg]
  let root (s : ℝ) := Real.exp (Real.log (h s)*(n:ℝ)⁻¹)
  have ar : AnalyticAt ℝ root b := analyticAt_rexp.comp ((ah.log pos).mul analyticAt_const)
  let x (s : ℝ) := (s-b)*root s
  have ax : AnalyticAt ℝ x b := (analyticAt_id.sub analyticAt_const).mul ar
  have dx : HasDerivAt x (root b) b := by
    have idd : HasDerivAt (fun s : ℝ => s-b) 1 b := (hasDerivAt_id b).sub_const b
    simpa using! idd.mul ar.differentiableAt.hasDerivAt
  have equiv := ((ax.contDiffAt (n := 1)).hasStrictDerivAt' dx (by norm_num)).hasStrictFDerivAt_equiv
    (Real.exp_pos _).ne'
  let e := equiv.toOpenPartialHomeomorph x
  have eb : b∈e.source := equiv.mem_toOpenPartialHomeomorph_source
  have center : e b=0 := by change (b-b)*root b=0;ring
  have inv : AnalyticAt ℝ e.symm 0 := by rw [←center];exact e.analyticAt_symm' eb ax equiv.hasFDerivAt.fderiv
  refine ⟨⟨n,positive,e,eb,center,ax,inv,?_⟩⟩
  filter_upwards [fac,agree,continuousAt_const.eventually_lt ah.continuousAt pos] with s eq same hs
  change |k s|=|(s-b)*root s|^n
  rw [eq,smul_eq_mul,abs_mul,abs_pow,abs_mul,mul_pow,abs_of_pos (Real.exp_pos _ : 0<root s)]
  rw [←Real.rpow_def_of_pos hs,Real.rpow_inv_natCast_pow hs.le positive.ne',same]

end Trefoil
