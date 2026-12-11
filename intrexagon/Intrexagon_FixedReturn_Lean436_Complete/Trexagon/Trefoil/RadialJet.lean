import TrexagonCompat
import Trefoil.TransverseContact
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.OfScalars

namespace Trefoil
open Set Filter
open scoped Topology

theorem injOn_of_odd_order {f : ℝ → ℝ} {b : ℝ} (af : AnalyticAt ℝ f b) {n : ℕ}
    (odd : Odd n) (order : af.order=n) : ∃ U ∈ 𝓝 b, InjOn f U := by
  obtain ⟨g,ag,gn,fac⟩ := af.order_eq_nat_iff.mp order
  let h (t : ℝ) := g b*g t
  have pos : 0<h b := mul_self_pos.mpr gn
  have ah : AnalyticAt ℝ h b := analyticAt_const.mul ag
  let root (t : ℝ) := (h t)^((n:ℝ)⁻¹)
  have cr : ContDiffAt ℝ 1 root b := ah.contDiffAt.rpow_const_of_ne pos.ne'
  let F (t : ℝ) := (t-b)*root t
  have df : HasStrictDerivAt F (root b) b := by
    have hd : HasDerivAt (fun t : ℝ => t-b) 1 b := (hasDerivAt_id b).sub_const b
    have DF : HasDerivAt F (root b) b := by simpa using! hd.mul (cr.differentiableAt (by norm_num)).hasDerivAt
    exact ((contDiffAt_id.sub contDiffAt_const).mul cr).hasStrictDerivAt' DF (by norm_num)
  have rn : root b≠0 := (Real.rpow_pos_of_pos pos _).ne'
  have strict := df.hasStrictFDerivAt_equiv rn
  let e := strict.toOpenPartialHomeomorph F
  have eb : b∈e.source := strict.mem_toOpenPartialHomeomorph_source
  have localEq : ∀ᶠ t in 𝓝 b, F t ^ n=g b*f t := by
    filter_upwards [fac,continuousAt_const.eventually_lt ah.continuousAt pos] with t eq pt
    rw [eq,smul_eq_mul]; dsimp [F,root]; rw [mul_pow,Real.rpow_inv_natCast_pow pt.le (by obtain ⟨k,hk⟩ := odd;omega)];ring
  refine ⟨e.source ∩ {t | F t^n=g b*f t},inter_mem (e.open_source.mem_nhds eb) localEq,?_⟩
  intro x hx y hy eq
  exact e.injOn hx.1 hy.1 (odd.strictMono_pow.injective (hx.2.trans ((congrArg (g b*·) eq).trans hy.2.symm)))

theorem order_of_first_derivative_term {f : ℝ → ℝ} {b : ℝ} (af : AnalyticAt ℝ f b)
    {n : ℕ} (lower : ∀ j<n, iteratedDeriv j f b=0) (first : iteratedDeriv n f b≠0) :
    af.order=n := by
  classical
  let p := FormalMultilinearSeries.ofScalars ℝ (fun j => iteratedDeriv j f b / j.factorial)
  have hp : HasFPowerSeriesAt f p b := af.hasFPowerSeriesAt
  have N : p n≠0 := by simpa [p,FormalMultilinearSeries.ofScalars_eq_zero,Nat.factorial_ne_zero] using! first
  have ne : p≠0 := fun h => N (by rw [h];rfl)
  have en : p.order=n := by
    apply le_antisymm
    · exact Nat.sInf_le N
    · apply Nat.le_of_not_gt;intro h
      apply p.apply_order_ne_zero ne
      simp [p,FormalMultilinearSeries.ofScalars_eq_zero,lower _ h]
  apply af.order_eq_nat_iff.mpr
  rw [←en]
  exact ⟨_,⟨_,hp.has_fpower_series_iterate_dslope_fslope p.order⟩,hp.iterate_dslope_fslope_ne_zero ne,
    Filter.Eventually.of_forall hp.eq_pow_order_mul_iterate_dslope⟩

theorem radial_analytic (K : AnalyticKnot) (a b : ℝ) (N : Space →L[ℝ] ℝ) :
    AnalyticAt ℝ (fun s => N (K.curve s-K.curve a)) b :=
  (N.analyticAt _).comp ((K.analytic b trivial).sub analyticAt_const)

def oddRadialJet (K : AnalyticKnot) (a b : ℝ) : Prop :=
  ∃ N : Space →L[ℝ] ℝ, ∃ n : ℕ, Odd n ∧
    (radial_analytic K a b N).order=n

theorem odd_jet_separates_rays (K : AnalyticKnot) {a b : ℝ}
    (distinct : K.curve b≠K.curve a) (jet : oddRadialJet K a b) :
    ∃ U ∈ 𝓝 b, ∀ u ∈ U, ∀ t ∈ U, ∀ z : ℝ, z≠0 →
      K.curve u=edge (K.curve a) (K.curve t) z → u=t := by
  obtain ⟨N,n,odd,ord⟩ := jet
  obtain ⟨i,I⟩ : ∃ i, K.curve b i-K.curve a i≠0 := by
    by_contra! H; exact distinct (by ext i;exact sub_eq_zero.mp (H i))
  let d (s : ℝ) := K.curve s i-K.curve a i
  let f (s : ℝ) := N (K.curve s-K.curve a)
  have ad : AnalyticAt ℝ d b := (K.coordAt i b).sub analyticAt_const
  have af : AnalyticAt ℝ f b := (N.analyticAt _).comp ((K.analytic b trivial).sub analyticAt_const)
  have ratio : AnalyticAt ℝ (fun s => f s/d s) b := af.div ad I
  obtain ⟨g,G,gn,A⟩ := af.order_eq_nat_iff.mp ord
  have o : ratio.order=n := ratio.order_eq_nat_iff.mpr ⟨fun s => g s/d s,G.div ad I,div_ne_zero gn I,by
    filter_upwards [A] with s e;rw [e];simp only [smul_eq_mul];ring⟩
  obtain ⟨U,mem,inj⟩ := injOn_of_odd_order ratio odd o
  refine ⟨U,mem,?_⟩
  intro u hu t ht z zn E
  have vec : K.curve u-K.curve a=z • (K.curve t-K.curve a) := by rw [E];unfold edge;module
  have fE : f u=z*f t := by simpa [f] using! congrArg N vec
  have dE : d u=z*d t := congrArg (fun v : Space => v i) vec
  apply inj hu ht
  change f u/d u=f t/d t
  rw [fE,dE,mul_div_mul_left _ _ zn]

end Trefoil
