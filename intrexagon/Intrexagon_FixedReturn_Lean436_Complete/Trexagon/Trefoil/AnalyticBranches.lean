import TrexagonCompat
import Trefoil.PowerCoordinate

namespace Trefoil
open Set Filter
open scoped Topology

private theorem fixed_sign {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) (x : ℕ → ℝ) :
    ∃ c : ℝ, c≠0 ∧ ∃ᶠ n in atTop, P n ∧ x n=c*|x n| := by
  have cases : ∃ᶠ n in atTop, (P n ∧ 0≤x n) ∨ (P n ∧ x n<0) :=
    h.mono (fun n H => (le_or_gt 0 (x n)).imp (fun pos => ⟨H,pos⟩) (fun neg => ⟨H,neg⟩))
  rcases frequently_or_distrib.mp cases with plus|minus
  · exact ⟨1,one_ne_zero,plus.mono fun n ⟨p,s⟩ => ⟨p,by simp [abs_of_nonneg s]⟩⟩
  · exact ⟨-1,by norm_num,minus.mono fun n ⟨p,s⟩ => ⟨p,by simp [abs_of_neg s]⟩⟩

theorem analytic_branch_of_coincidences {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V W : ℝ → E} {f g : ℝ → ℝ} {b u : ℝ}
    (AV : AnalyticAt ℝ V b) (AW : AnalyticAt ℝ W u)
    (X : PowerCoordinate f b) (Y : PowerCoordinate g u) (values : f b=g u)
    {t s : ℕ → ℝ} (T : Tendsto t atTop (𝓝 b)) (S : Tendsto s atTop (𝓝 u))
    (away : ∀ n, t n≠b) (height : ∀ᶠ n in atTop, f (t n)=g (s n))
    (same : ∀ᶠ n in atTop, V (t n)=W (s n)) :
    ∃ B U : ℝ → ℝ, B 0=b ∧ U 0=u ∧ AnalyticAt ℝ B 0 ∧ AnalyticAt ℝ U 0 ∧
      (∀ᶠ r in 𝓝[≠] (0:ℝ), B r≠b) ∧ (∀ᶠ r in 𝓝 (0:ℝ), V (B r)=W (U r)) := by
  let x (n : ℕ) := X.chart (t n)
  let y (n : ℕ) := Y.chart (s n)
  have XT : Tendsto x atTop (𝓝 0) := X.center ▸ (X.analytic.continuousAt.tendsto.comp T)
  let r (n : ℕ) := |x n|^((Y.degree:ℝ)⁻¹)
  have hpos : (0:ℝ)<(Y.degree:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Y.positive)
  have R : Tendsto r atTop (𝓝 0) := by
    have ax : Tendsto (fun n => |x n|) atTop (𝓝 0) := by simpa using! XT.abs
    simpa [r,Real.zero_rpow hpos.ne'] using!
      (Real.continuousAt_rpow_const 0 (Y.degree:ℝ)⁻¹ (Or.inr hpos.le)).tendsto.comp ax
  have xn : ∀ᶠ n in atTop, x n≠0 := by
    filter_upwards [T.eventually (X.chart.open_source.mem_nhds X.inside)] with n hn eq
    exact away n (X.chart.injOn hn X.inside (eq.trans X.center.symm))
  have rn : ∀ᶠ n in atTop, r n≠0 := xn.mono (fun n H => (Real.rpow_pos_of_pos (abs_pos.mpr H) _).ne')
  have punct : Tendsto r atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨R,rn⟩
  have xPow (n : ℕ) : r n^Y.degree=|x n| := Real.rpow_inv_natCast_pow (abs_nonneg _) Y.positive.ne'
  have yPow : ∀ᶠ n in atTop, r n^X.degree=|y n| := by
    filter_upwards [T.eventually X.value,S.eventually Y.value,height] with n ex ey xy
    apply (pow_left_inj₀ (pow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) (abs_nonneg _) Y.positive.ne').mp
    rw [←pow_mul,Nat.mul_comm,pow_mul,xPow]
    exact ex.symm.trans (by rw [xy,values];exact ey)
  obtain ⟨c,cn,cf⟩ := fixed_sign (Frequently.of_forall (fun _ => trivial)) x
  obtain ⟨d,_,sf⟩ := fixed_sign cf y
  let v (r : ℝ) := c*r^Y.degree
  let w (r : ℝ) := d*r^X.degree
  have v0 : v 0=0 := by simp [v,zero_pow Y.positive.ne']
  have w0 : w 0=0 := by simp [w,zero_pow X.positive.ne']
  let B (r : ℝ) := X.chart.symm (v r)
  let U (r : ℝ) := Y.chart.symm (w r)
  have X0 : X.chart.symm 0=b := by rw [←X.center];exact X.chart.left_inv X.inside
  have Y0 : Y.chart.symm 0=u := by rw [←Y.center];exact Y.chart.left_inv Y.inside
  have b0 : B 0=b := by dsimp [B];rw [v0,X0]
  have u0 : U 0=u := by dsimp [U];rw [w0,Y0]
  have av : AnalyticAt ℝ v 0 := analyticAt_const.mul (analyticAt_id.pow _)
  have aw : AnalyticAt ℝ w 0 := analyticAt_const.mul (analyticAt_id.pow _)
  have aB : AnalyticAt ℝ B 0 := (v0.symm ▸ X.inverseAnalytic).comp av
  have aU : AnalyticAt ℝ U 0 := (w0.symm ▸ Y.inverseAnalytic).comp aw
  refine ⟨B,U,b0,u0,aB,aU,?_,?_⟩
  · have target : v 0 ∈ X.chart.target := by rw [v0,←X.center];exact X.chart.map_source X.inside
    filter_upwards [self_mem_nhdsWithin,(av.continuousAt.eventually
      (X.chart.open_target.mem_nhds target)).filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)] with r hr h e
    have q : v r=0 := (X.chart.right_inv h).symm.trans ((congrArg X.chart e).trans X.center)
    exact (mul_ne_zero cn (pow_ne_zero _ (show r≠0 from hr))) q
  · apply ((b0.symm ▸ AV).comp aB).frequently_eq_iff_eventually_eq ((u0.symm ▸ AW).comp aU) |>.mp
    apply punct.frequently
    apply (sf.and_eventually (yPow.and (same.and ((T.eventually (X.chart.open_source.mem_nhds X.inside)).and
      (S.eventually (Y.chart.open_source.mem_nhds Y.inside)))))).mono
    rintro n ⟨⟨⟨_,ex⟩,ey⟩,powY,eq,tx,sy⟩
    have L : v (r n)=x n := by dsimp [v];rw [xPow];exact ex.symm
    have G : w (r n)=y n := by dsimp [w];rw [powY];exact ey.symm
    change V (X.chart.symm (v (r n)))=W (Y.chart.symm (w (r n)))
    rw [L,G,X.chart.left_inv tx,Y.chart.left_inv sy,eq]

end Trefoil
