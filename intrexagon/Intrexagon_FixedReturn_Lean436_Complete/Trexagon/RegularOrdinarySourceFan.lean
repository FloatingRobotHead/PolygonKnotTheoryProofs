import TrexagonCompat
import RegularSourceGraphs
import Trefoil.SourceFan
import Trefoil.ShortcutFan
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology RealInnerProductSpace NNReal
noncomputable section

theorem sourceFan_of_positive_angular_derivative (K : AnalyticKnot) {a b : ℝ}
    (hb : b ∈ Ioo a (a+1)) (D N : Space →L[ℝ] ℝ)
    (tangent : D (deriv K.curve a)=0)
    (depth : ∀ s ∈ Ioo a (a+1), 0 < D (K.curve s-K.curve a))
    (forward : 0 < deriv (fun s => N (K.curve s-K.curve a)/D (K.curve s-K.curve a)) b) :
    ∃ F : SourceFan K a b, F.D=D ∧ F.N=N ∧ 0 < deriv F.h b := by
  let O := K.curve a
  let f (s : ℝ) := N (K.curve s-O)/D (K.curve s-O)
  have A (s : ℝ) (hs : s ∈ Ioo a (a+1)) : AnalyticAt ℝ f s :=
    (radial_analytic K a s N).div (radial_analytic K a s D) (depth s hs).ne'
  obtain ⟨ρ,hρ,window⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_const.eventually_lt (A b hb).deriv.continuousAt forward).and
      (isOpen_Ioo.mem_nhds hb))
  let l := b-ρ/2
  let r := b+ρ/2
  have lr : l < r := by dsimp [l,r]; linarith
  have W (s : ℝ) (hs : s ∈ Icc l r) : 0 < deriv f s ∧ s ∈ Ioo a (a+1) := by
    apply window
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [l,r] at hs
    constructor <;> linarith [hs.1,hs.2]
  have left := W l (left_mem_Icc.mpr lr.le)
  have right := W r (right_mem_Icc.mpr lr.le)
  have mono : StrictMonoOn f (Icc l r) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun s hs => (A s (W s hs).2).continuousAt.continuousWithinAt)
      (fun s hs => (W s (interior_subset hs)).1)
  let X := Icc l r
  have cont : ContinuousOn f X :=
    fun s hs => (A s (W s hs).2).continuousAt.continuousWithinAt
  have lo := left_mem_Icc.mpr lr.le
  have hi := right_mem_Icc.mpr lr.le
  have gap : f l < f r := mono lo hi lr
  let proj (s : X) : Icc (f l) (f r) :=
    ⟨f s,mono.monotoneOn lo s.property s.property.1,
      mono.monotoneOn s.property hi s.property.2⟩
  have sur : Function.Surjective proj := by
    intro y
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc lr.le cont y.property
    exact ⟨⟨s,hs⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective proj ⟨fun u v h => Subtype.ext
    (mono.injOn u.property v.property (congrArg Subtype.val h)),sur⟩
  have ce : Continuous e := cont.restrict.subtype_mk _
  let E := ce.homeoOfEquivCompactToT2
  let clip := projIcc (f l) (f r) gap.le
  let inv (h : ℝ) := E.symm (clip h)
  have cinv : Continuous inv := E.symm.continuous.comp (LipschitzWith.projIcc gap.le).continuous
  have C : Continuous K.curve := continuous_iff_continuousAt.mpr
    (fun s => (K.analytic s trivial).continuousAt)
  let V : C(ℝ,Space) := ⟨fun h => K.curve (inv h)-O,
    (C.comp (continuous_subtype_val.comp cinv)).sub continuous_const⟩
  obtain ⟨m,hm,minOn⟩ := isCompact_Icc.exists_isMinOn (show X.Nonempty from ⟨l,lo⟩)
    (D.continuous.comp (C.sub continuous_const)).continuousOn
  obtain ⟨M,_,maxOn⟩ := isCompact_Icc.exists_isMaxOn (show X.Nonempty from ⟨l,lo⟩)
    ((C.sub (continuous_const (y := O))).norm).continuousOn
  let F : Fan := ⟨O,D,N,V,D (K.curve m-O),depth m (W m hm).2,
    fun h => minOn (inv h).property,‖K.curve M-O‖,fun h => maxOn (inv h).property⟩
  have mid : l < b ∧ b < r := by dsimp [l,r]; constructor <;> linarith
  let S : SourceFan K a b := {
    toFan := F
    l := l
    r := r
    al := left.2.1
    lb := mid.1
    br := mid.2
    ra := right.2.2
    origin := rfl
    tangent := tangent
    positiveDepth := depth
    ordered := mono
    point := by
      intro s hs
      have h : inv (f s)=⟨s,hs⟩ := by
        change E.symm (clip (E ⟨s,hs⟩).val)=_
        rw [show clip (E ⟨s,hs⟩).val=E ⟨s,hs⟩ from projIcc_val _ _,E.symm_apply_apply]
      change K.curve (inv (f s))-O=_
      rw [h]
    angular := by
      intro h hh
      have eq : f (inv h)=h := (congrArg Subtype.val (E.apply_symm_apply (clip h))).trans
        (congrArg Subtype.val (projIcc_of_mem gap.le hh))
      exact (div_eq_iff (depth _ (W _ (inv h).property).2).ne').mp eq }
  exact ⟨S,rfl,rfl,forward⟩

theorem SourceFan.analytic_generator {K : AnalyticKnot} {a b : ℝ}
    (F : SourceFan K a b) (ordinary : deriv F.h b ≠ 0) :
    AnalyticAt ℝ F.V (F.h b) := by
  have hb : b ∈ Ioo a (a+1) := ⟨F.al.trans F.lb,F.br.trans F.ra⟩
  have A : AnalyticAt ℝ F.h b := by
    change AnalyticAt ℝ (fun s => F.N (K.curve s-F.O)/F.D (K.curve s-F.O)) b
    rw [F.origin]
    exact (radial_analytic K a b F.N).div (radial_analytic K a b F.D)
      (by rw [←F.origin]; exact (F.positiveDepth b hb).ne')
  have equiv := ((A.contDiffAt (n := 1)).hasStrictDerivAt_deriv (by norm_num)).hasStrictFDerivAt_equiv ordinary
  let e := equiv.toOpenPartialHomeomorph F.h
  have eb : b ∈ e.source := equiv.mem_toOpenPartialHomeomorph_source
  have inverseAnalytic : AnalyticAt ℝ e.symm (F.h b) :=
    e.analyticAt_symm' eb A equiv.hasFDerivAt.fderiv
  have inverseLimit : Tendsto e.symm (𝓝 (F.h b)) (𝓝 b) := e.tendsto_symm eb
  have eq : ∀ᶠ h in 𝓝 (F.h b), F.V h=K.curve (e.symm h)-F.O := by
    filter_upwards [inverseLimit.eventually
      (isOpen_Ioo.mem_nhds (show b ∈ Ioo F.l F.r from ⟨F.lb,F.br⟩)),
      e.eventually_right_inverse' eb] with h inside right
    have point := F.point (e.symm h) (Ioo_subset_Icc_self inside)
    change F.V (F.h (e.symm h))=_ at point
    change F.h (e.symm h)=h at right
    rwa [right] at point
  have analytic : AnalyticAt ℝ (fun h => K.curve (e.symm h)-F.O) (F.h b) :=
    ((K.analytic (e.symm (F.h b)) trivial).comp inverseAnalytic).sub analyticAt_const
  exact analytic.congr (eq.mono fun _ h => h.symm)

theorem SourceFan.generator_lipschitz {K : AnalyticKnot} {a b : ℝ}
    (F : SourceFan K a b) (ordinary : deriv F.h b ≠ 0) :
    ∃ (C D : ℝ≥0) (U : Set ℝ), U ∈ 𝓝 (F.h b) ∧
      LipschitzOnWith C F.V U ∧ LipschitzOnWith D (deriv F.V) U := by
  have A := F.analytic_generator ordinary
  obtain ⟨C,U,hU,lip⟩ := (A.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨D,V,hV,dLip⟩ := (A.deriv.contDiffAt (n := 1)).exists_lipschitzOnWith
  exact ⟨C,D,U ∩ V,inter_mem hU hV,lip.mono inter_subset_left,dLip.mono inter_subset_right⟩

end
end Trefoil.Slide

namespace Trefoil.Cone
open Set
open scoped Topology RealInnerProductSpace
noncomputable section

theorem ordinary_source_fan {K : AnalyticKnot} {a t p : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (anchor : K.curve a=0) (exposed : Exposed K a)
    (terminal : LateralHit K t 1 p) :
    ∃ F : Slide.SourceFan K a t, 0 < deriv F.h t ∧ AnalyticAt ℝ F.V (F.h t) := by
  obtain ⟨n,tangent,support⟩ := exposed
  let D : Space →L[ℝ] ℝ := -(innerSL ℝ n)
  let N : Space →L[ℝ] ℝ := terminal.velocity 0 • EuclideanSpace.proj 1
  have depth (s : ℝ) (hs : s ∈ Ioo a (a+1)) : 0 < D (K.curve s-K.curve a) := by
    change 0 < -⟪n,K.curve s-K.curve a⟫
    rw [inner_sub_right]
    linarith [support s (Cap.distinct_anchor K ha hs)]
  let numer (s : ℝ) := N (K.curve s-K.curve a)
  let denom (s : ℝ) := D (K.curve s-K.curve a)
  have at0 := terminal.germ.self_of_nhds
  have y0 : K.curve t 1=0 := by simpa using! at0.1
  have numeratorZero : numer t=0 := by simp [numer,N,anchor,y0]
  have numeratorDerivative : HasDerivAt numer ((terminal.velocity 0)^2) t := by
    simpa [numer,N,anchor,EuclideanSpace.proj,smul_eq_mul,pow_two] using!
      terminal.hasDerivAt_transverse.const_mul (terminal.velocity 0)
  have denomDerivative : HasDerivAt denom (D (deriv K.curve t)) t :=
    D.hasFDerivAt.comp_hasDerivAt t
      ((K.analytic t trivial).differentiableAt.hasDerivAt.sub_const _)
  have forward : 0 < deriv (fun s => numer s/denom s) t := by
    change 0 < deriv (numer / denom) t
    rw [(numeratorDerivative.div denomDerivative (depth t ht).ne').deriv,
      numeratorZero,zero_mul,sub_zero]
    exact div_pos (mul_pos (sq_pos_of_ne_zero terminal.transverse) (depth t ht))
      (sq_pos_of_ne_zero (depth t ht).ne')
  obtain ⟨F,_,_,positive⟩ := Slide.sourceFan_of_positive_angular_derivative K ht D N
    (by change -⟪n,deriv K.curve a⟫=0; rw [tangent,neg_zero]) depth forward
  exact ⟨F,positive,F.analytic_generator positive.ne'⟩

end
end Trefoil.Cone
