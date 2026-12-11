import TrexagonCompat
import Trefoil.GenericSweep

namespace Trefoil
open Set Filter
open scoped Topology

theorem contact_interval_of_regular_spectator (K : AnalyticKnot) {a b u z : ℝ}
    (ha : a ∈ Ico 0 1) (hb : b ∈ Ioo a (a+1)) (hu : u ∈ Ioo a b)
    (hz : z ∈ Ioo (0:ℝ) 1) (E : K.curve u=edge (K.curve a) (K.curve b) z)
    (regular : ¬endpointTangent K a u)
    (cl : (!₂[b,u,z] : Space) ∈ closure {p : Space | p 0≠b ∧
      K.curve (p 1)=edge (K.curve a) (K.curve (p 0)) (p 2)}) :
    ∀ᶠ t in 𝓝 b, contact K a t := by
  let d (s : ℝ) (i : Fin 3) := K.curve s i-K.curve a i
  have A (k : Fin 3) (s : ℝ) : AnalyticAt ℝ (fun t => d t k) s := (K.coordAt k s).sub analyticAt_const
  have D (k : Fin 3) (s : ℝ) : HasDerivAt (fun t => d t k) (deriv K.curve s k) s := by
    rw [←Cap.coordinate_velocity];exact (K.coordAt k s).differentiableAt.hasDerivAt.sub_const _
  have scale {s t c : ℝ} (e : K.curve s=edge (K.curve a) (K.curve t) c) (k : Fin 3) :
      d s k=c*d t k := by
    have h := congrArg (fun v : Space => v k) e
    change K.curve s k=(1-c)*K.curve a k+c*K.curve t k at h
    dsimp [d];rw [h];ring
  obtain ⟨i,I⟩ : ∃ i, d u i≠0 := by
    by_contra! H
    exact Cap.distinct_anchor K ha ⟨hu.1,hu.2.trans hb.2⟩ (by ext k;exact sub_eq_zero.mp (H k))
  have Ib : d b i≠0 := by intro h;apply I;rw [scale E i,h,mul_zero]
  obtain ⟨j,J⟩ : ∃ j, deriv K.curve u j*d u i - d u j*deriv K.curve u i≠0 := by
    by_contra! h
    have V : deriv K.curve u i≠0 := by
      intro flat
      apply K.regular u;ext k
      have eq := h k
      rw [flat,mul_zero,sub_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_right I
    apply regular
    refine ⟨d u i/deriv K.curve u i,?_⟩
    ext k
    change d u k = _ * deriv K.curve u k
    field_simp [V];linarith [h k]
  let f (s : ℝ) := d s j/d s i
  have au : AnalyticAt ℝ f u := (A j u).div (A i u) I
  have ab : AnalyticAt ℝ f b := (A j b).div (A i b) Ib
  have DF := (D j u).div (D i u) I
  have strict := (au.contDiffAt (n := 1)).hasStrictDerivAt' DF (by norm_num)
  have equiv := strict.hasStrictFDerivAt_equiv (div_ne_zero J (pow_ne_zero 2 I))
  let e := equiv.toOpenPartialHomeomorph f
  have eu : u ∈ e.source := equiv.mem_toOpenPartialHomeomorph_source
  have equalF {r s c : ℝ} (h : K.curve r=edge (K.curve a) (K.curve s) c) (cn : c≠0) : f r=f s := by
    dsimp [f];rw [scale h j,scale h i,mul_div_mul_left _ _ cn]
  have fb := equalF E hz.1.ne'
  let U (t : ℝ) := e.symm (f t)
  have inv : AnalyticAt ℝ e.symm (f b) := by
    rw [←fb];exact e.analyticAt_symm' eu au equiv.hasFDerivAt.fderiv
  have aU : AnalyticAt ℝ U b := inv.comp ab
  have Ub : U b=u := by change e.symm (f b)=u;rw [←fb];exact e.left_inv eu
  let Z (t : ℝ) := d (U t) i/d t i
  have aZ : AnalyticAt ℝ Z b := ((A i (U b)).comp aU).div (A i b) Ib
  have Zb : Z b=z := by dsimp [Z];rw [Ub,scale E i];field_simp
  let F (t : ℝ) := K.curve (U t)-edge (K.curve a) (K.curve t) (Z t)
  have af : AnalyticAt ℝ F b := ((K.analytic _ trivial).comp aU).sub
    (((analyticAt_const.sub aZ).fun_smul analyticAt_const).add (aZ.fun_smul (K.analytic b trivial)))
  obtain ⟨p,H,P⟩ := mem_closure_iff_seq_limit.mp cl
  have lim (k : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).continuous.continuousAt.tendsto.comp P)
  have T : Tendsto (fun n => p n 0) atTop (𝓝 b) := lim 0
  have W : Tendsto (fun n => p n 1) atTop (𝓝 u) := lim 1
  have S : Tendsto (fun n => p n 2) atTop (𝓝 z) := lim 2
  have C : ∀ᶠ n in atTop, F (p n 0)=0 := by
    filter_upwards [W.eventually (e.open_source.mem_nhds eu),S.eventually (isOpen_ne.mem_nhds hz.1.ne'),
      T.eventually ((A i b).continuousAt.eventually_ne Ib)] with n en nz den
    have hit := (H n).2
    have eq : U (p n 0)=p n 1 := by change e.symm (f (p n 0))=_;rw [←equalF hit nz];exact e.left_inv en
    have ze : Z (p n 0)=p n 2 := by dsimp [Z];rw [eq,scale hit i];field_simp
    dsimp [F];rw [eq,ze,hit,sub_self]
  have punct : Tendsto (fun n => p n 0) atTop (𝓝[≠] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨T,Eventually.of_forall (fun n => (H n).1)⟩
  have localZero := af.frequently_zero_iff_eventually_zero.mp (punct.frequently C.frequently)
  have Ut : Tendsto U (𝓝 b) (𝓝 u) := by simpa [Ub] using! aU.continuousAt.tendsto
  have Zt : Tendsto Z (𝓝 b) (𝓝 z) := by simpa [Zb] using! aZ.continuousAt.tendsto
  filter_upwards [localZero,tendsto_const_nhds.eventually_lt Ut hu.1,Ut.eventually_lt tendsto_id hu.2,
    Zt.eventually (isOpen_Ioo.mem_nhds hz)] with t zero lo hi frac
  exact ⟨U t,⟨lo,hi⟩,Z t,frac,sub_eq_zero.mp zero⟩

end Trefoil
