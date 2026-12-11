import TrexagonCompat
import FocusSymmetricCut
import MovingFocusCrossingSigns
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

theorem continuous_unique_interval_zero {P : Type*} [TopologicalSpace P]
    (F : P × Time → ℝ) (cF : Continuous F)
    (zeros : ∀ p, ∃! k : Time, F (p,k) = 0) :
    ∃ k : C(P,Time), ∀ p, F (p,k p) = 0 := by
  classical
  let k (p : P) : Time := (zeros p).choose
  have hk (p : P) : F (p,k p) = 0 := (zeros p).choose_spec.1
  have unique (p : P) (v : Time) (hv : F (p,v) = 0) : v = k p :=
    (zeros p).choose_spec.2 v hv
  have ck : Continuous k := by
    rw [continuous_iff_isClosed]
    intro S hS
    have closed : IsClosed {v : P × Time | F v = 0 ∧ v.2 ∈ S} :=
      (isClosed_eq cF continuous_const).inter (hS.preimage continuous_snd)
    have eq : k ⁻¹' S = Prod.fst '' {v : P × Time | F v = 0 ∧ v.2 ∈ S} := by
      ext p
      constructor
      · intro hp
        exact ⟨(p,k p),⟨hk p,hp⟩,rfl⟩
      · rintro ⟨⟨q,v⟩,⟨zero,mem⟩,rfl⟩
        simpa only [unique q v zero] using! mem
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ closed
  exact ⟨⟨k,ck⟩,hk⟩

def cutLinear (a b k : ℝ) : ℝ := (1-k)*a+k*b

private theorem cutLinear_hasDerivAt (a b k : ℝ) :
    HasDerivAt (cutLinear a b) (b-a) k := by
  convert! (((hasDerivAt_const k (1:ℝ)).sub (hasDerivAt_id k)).mul_const a).add
    ((hasDerivAt_id k).mul_const b) using 1 <;> simp [cutLinear,sub_eq_add_neg,add_comm]

private theorem cutLinear_bounds {a b m M k : ℝ}
    (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) (hk : k ∈ Icc (0:ℝ) 1) :
    cutLinear a b k ∈ Icc m M :=
  convex_Icc m M ha hb (sub_nonneg.mpr hk.2) hk.1 (sub_add_cancel 1 k)

def cutPencilHeight (xa xb ya yb : ℝ) (ψ : ℝ → ℝ) (k : ℝ) : ℝ :=
  cutLinear xa xb k * ψ (cutLinear ya yb k / cutLinear xa xb k)

theorem cut_pencil_height_lipschitz {xa xb ya yb m M Y D E η : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (xA : xa ∈ Icc m M) (xB : xb ∈ Icc m M)
    (yA : |ya| ≤ Y) (yB : |yb| ≤ Y) (small : Y/m ≤ η)
    (ψ : ℝ → ℝ)
    (diff : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ ψ t)
    (height : ∀ t ∈ Icc (-η) η, |ψ t| ≤ D*t^2)
    (slope : ∀ t ∈ Icc (-η) η, |deriv ψ t| ≤ E*|t|) :
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      |cutPencilHeight xa xb ya yb ψ v - cutPencilHeight xa xb ya yb ψ u| ≤
        (2*M*D/m^2 + 4*M^2*E/m^3)*Y^2*|v-u| := by
  let X := cutLinear xa xb
  let W := cutLinear ya yb
  let θ (k : ℝ) := W k / X k
  let L := (2*M*D/m^2 + 4*M^2*E/m^3)*Y^2
  have xbound {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : X k ∈ Icc m M :=
    cutLinear_bounds xA xB hk
  have ybound {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : |W k| ≤ Y :=
    abs_le.mpr (cutLinear_bounds (abs_le.mp yA) (abs_le.mp yB) hk)
  have xp {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : 0 < X k := hm.trans_le (xbound hk).1
  have tb {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : |θ k| ≤ Y/m := by
    dsimp [θ]
    rw [abs_div,abs_of_pos (xp hk)]
    exact div_le_div₀ hY (ybound hk) hm (xbound hk).1
  have td {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : θ k ∈ Icc (-η) η :=
    abs_le.mp ((tb hk).trans small)
  have dx : |xb-xa| ≤ 2*M := by
    calc |xb-xa| ≤ |xb|+|xa| := abs_sub _ _
         _ ≤ M+M := add_le_add
           (by rw [abs_of_pos (hm.trans_le xB.1)]; exact xB.2)
           (by rw [abs_of_pos (hm.trans_le xA.1)]; exact xA.2)
         _ = 2*M := by ring
  have dy : |yb-ya| ≤ 2*Y := (abs_sub _ _).trans (by linarith)
  let θ' (k : ℝ) := ((yb-ya)*X k-W k*(xb-xa))/(X k)^2
  have dθ {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : HasDerivAt θ (θ' k) k :=
    (cutLinear_hasDerivAt ya yb k).div (cutLinear_hasDerivAt xa xb k) (xp hk).ne'
  have db {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : |θ' k| ≤ 4*M*Y/m^2 := by
    have numerator : |(yb-ya)*X k-W k*(xb-xa)| ≤ 4*M*Y := by
      calc |(yb-ya)*X k-W k*(xb-xa)| ≤ |(yb-ya)*X k|+|W k*(xb-xa)| := abs_sub _ _
           _ = |yb-ya| *X k+|W k| *|xb-xa| := by rw [abs_mul,abs_mul,abs_of_pos (xp hk)]
           _ ≤ (2*Y)*M+Y*(2*M) := add_le_add
             (mul_le_mul dy (xbound hk).2 (xp hk).le (by positivity))
             (mul_le_mul (ybound hk) dx (abs_nonneg _) hY)
           _ = 4*M*Y := by ring
    dsimp [θ']
    rw [abs_div,abs_of_nonneg (sq_nonneg (X k))]
    exact div_le_div₀ (by positivity) numerator (sq_pos_of_pos hm)
      (pow_le_pow_left₀ hm.le (xbound hk).1 2)
  let F' (k : ℝ) := (xb-xa)*ψ (θ k) + X k*(deriv ψ (θ k)*θ' k)
  have dF {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
      HasDerivAt (cutPencilHeight xa xb ya yb ψ) (F' k) k :=
    (cutLinear_hasDerivAt xa xb k).mul ((diff _ (td hk)).hasDerivAt.comp k (dθ hk))
  have bound {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : |F' k| ≤ L := by
    have hbψ : |ψ (θ k)| ≤ D*(Y/m)^2 :=
      (height _ (td hk)).trans (mul_le_mul_of_nonneg_left
        (by simpa using! pow_le_pow_left₀ (abs_nonneg _) (tb hk) 2) hD)
    have hdψ : |deriv ψ (θ k)| ≤ E*(Y/m) :=
      (slope _ (td hk)).trans (mul_le_mul_of_nonneg_left (tb hk) hE)
    calc |F' k| ≤ |(xb-xa)*ψ (θ k)|+|X k*(deriv ψ (θ k)*θ' k)| := abs_add_le _ _
         _ = |xb-xa| *|ψ (θ k)|+X k*(|deriv ψ (θ k)| *|θ' k|) := by
           rw [abs_mul,abs_mul,abs_mul,abs_of_pos (xp hk)]
         _ ≤ (2*M)*(D*(Y/m)^2)+M*((E*(Y/m))*(4*M*Y/m^2)) := add_le_add
           (mul_le_mul dx hbψ (abs_nonneg _) (by positivity))
           (mul_le_mul (xbound hk).2
             (mul_le_mul hdψ (db hk) (abs_nonneg _) (by positivity))
             (by positivity) hM.le)
         _ = L := by dsimp [L]; field_simp <;> ring
  intro u hu v hv
  simpa only [Real.norm_eq_abs] using! (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun k hk => (dF hk).hasDerivWithinAt) (fun k hk => by simpa only [Real.norm_eq_abs] using! bound hk) hu hv

theorem quadratic_pencil_differential_bounds {ψ : ℝ → ℝ}
    (aψ : AnalyticAt ℝ ψ 0) (order : aψ.order = 2) :
    ∃ η > 0, ∃ D > 0, ∃ E > 0,
      (∀ t ∈ Icc (-η) η, DifferentiableAt ℝ ψ t) ∧
      (∀ t ∈ Icc (-η) η, |ψ t| ≤ D*t^2) ∧
      (∀ t ∈ Icc (-η) η, |deriv ψ t| ≤ E*|t|) := by
  obtain ⟨g,ag,_,factor⟩ := aψ.order_eq_nat_iff (n := 2) |>.mp order
  let D := |g 0|+1
  let E := 2*D+(|deriv g 0|+1)
  have Dp : 0 < D := by dsimp [D]; positivity
  have Ep : 0 < E := by dsimp [E]; positivity
  have gbound : ∀ᶠ t in 𝓝 (0:ℝ), |g t| < D :=
    ag.continuousAt.tendsto.abs.eventually_lt_const (by dsimp [D]; linarith)
  have gdbound : ∀ᶠ t in 𝓝 (0:ℝ), |deriv g t| < |deriv g 0|+1 :=
    ag.deriv.continuousAt.tendsto.abs.eventually_lt_const (by linarith)
  have gdiff : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ g t := by
    obtain ⟨r,rp,hr⟩ := ag.exists_ball_analyticOnNhd
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) rp] with t ht
    exact (hr t ht).differentiableAt
  have pdiff : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ ψ t := by
    obtain ⟨r,rp,hr⟩ := aψ.exists_ball_analyticOnNhd
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) rp] with t ht
    exact (hr t ht).differentiableAt
  have fac : ψ =ᶠ[𝓝 (0:ℝ)] (fun t => t^2*g t) := by
    simpa only [sub_zero,smul_eq_mul] using! factor
  have all := fac.and (fac.deriv.and (gbound.and (gdbound.and (gdiff.and pdiff))))
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp all
  let η := min (r/2) 1
  have ηp : 0 < η := lt_min (half_pos rp) zero_lt_one
  have inside {t : ℝ} (ht : t ∈ Icc (-η) η) : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt ((min_le_left _ _).trans_lt (half_lt_self rp))
  refine ⟨η,ηp,D,Dp,E,Ep,fun t ht => (hr (inside ht)).2.2.2.2.2,?_,?_⟩
  · intro t ht
    obtain ⟨factor,_,bound,_,_,_⟩ := hr (inside ht)
    rw [factor,abs_mul,abs_of_nonneg (sq_nonneg t)]
    nlinarith [sq_nonneg t]
  · intro t ht
    obtain ⟨_,deq,bound,dbound,diff,_⟩ := hr (inside ht)
    have eq : deriv ψ t = 2*t*g t+t^2*deriv g t := by
      rw [deq]
      convert! (((hasDerivAt_id t).pow 2).mul diff.hasDerivAt).deriv using 1 <;> simp
    have small : |t| ≤ 1 := (abs_le.mpr ht).trans (min_le_right _ _)
    have sq : t^2 ≤ |t| := by nlinarith [abs_nonneg t,sq_abs t]
    rw [eq]
    calc |2*t*g t+t^2*deriv g t| ≤ |2*t*g t|+|t^2*deriv g t| := abs_add_le _ _
         _ = 2*|t| *|g t|+t^2*|deriv g t| := by
           rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
           norm_num
         _ ≤ 2*|t| *D+|t| *(|deriv g 0|+1) := add_le_add
           (mul_le_mul_of_nonneg_left bound.le (by positivity))
           (mul_le_mul sq dbound.le (abs_nonneg _) (abs_nonneg _))
         _ = E*|t| := by dsimp [E]; ring

def regularizedCutResidual (xa xb ya yb za zb h : ℝ) (ψ : ℝ → ℝ)
    (δ k : ℝ) : ℝ :=
  cutLinear (za-δ*h) (zb+δ*h) k-cutPencilHeight xa xb ya yb ψ k

theorem regularized_cut_residual_strictMono {xa xb ya yb za zb h L δ : ℝ}
    (hp : 0 < h) (hd : 0 ≤ δ) (ψ : ℝ → ℝ)
    (lip : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      |cutPencilHeight xa xb ya yb ψ v-cutPencilHeight xa xb ya yb ψ u| ≤ L*|v-u|)
    (gap : L < zb-za) :
    StrictMonoOn (regularizedCutResidual xa xb ya yb za zb h ψ δ) (Icc 0 1) := by
  intro u hu v hv uv
  have estimate := (le_abs_self _).trans (lip u hu v hv)
  rw [abs_of_pos (sub_pos.mpr uv)] at estimate
  have strict := mul_pos (sub_pos.mpr gap) (sub_pos.mpr uv)
  have correction := mul_nonneg (mul_nonneg hd hp.le) (sub_nonneg.mpr uv.le)
  dsimp [regularizedCutResidual,cutLinear]
  nlinarith

private theorem cut_contact_coordinates {xa xb ya yb za zb h δ θ k w : ℝ}
    (d ψ : ℝ → ℝ) (xn : cutLinear xa xb k ≠ 0)
    (contact : cutMix (xa,ya,za-δ*h) (xb,yb,zb+δ*h) k = w • outerPoint d ψ θ) :
    θ = cutLinear ya yb k/cutLinear xa xb k ∧
    regularizedCutResidual xa xb ya yb za zb h ψ δ k = 0 := by
  have ex := congrArg Prod.fst contact
  have ey := congrArg (fun v : CutPoint => v.2.1) contact
  have ez := congrArg (fun v : CutPoint => v.2.2) contact
  change cutLinear xa xb k = w*d θ at ex
  change cutLinear ya yb k = w*(d θ*θ) at ey
  change cutLinear (za-δ*h) (zb+δ*h) k = w*(d θ*ψ θ) at ez
  have θeq : θ = cutLinear ya yb k/cutLinear xa xb k := by
    apply (eq_div_iff xn).mpr
    rw [ex,ey]
    ring
  refine ⟨θeq,?_⟩
  dsimp [regularizedCutResidual,cutPencilHeight]
  rw [←θeq,ex,ez]
  ring

abbrev RegularizationStrength := {δ : ℝ // 0 ≤ δ}

theorem regularized_cut_continuation {xa xb ya yb za zb h m M Y D E η : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hp : 0 < h)
    (hY : 0 ≤ Y) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (xA : xa ∈ Icc m M) (xB : xb ∈ Icc m M)
    (yA : |ya| ≤ Y) (yB : |yb| ≤ Y) (small : Y/m ≤ η)
    (d ψ : ℝ → ℝ) (cd : ContinuousOn d (Icc (-η) η))
    (far : ∀ t ∈ Icc (-η) η, M < d t)
    (diff : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ ψ t)
    (height : ∀ t ∈ Icc (-η) η, |ψ t| ≤ D*t^2)
    (slope : ∀ t ∈ Icc (-η) η, |deriv ψ t| ≤ E*|t|)
    (gap : (2*M*D/m^2+4*M^2*E/m^3)*Y^2 < zb-za)
    (contacts : ∀ δ : ℝ, 0 ≤ δ → ∃ θ, |θ| ≤ Y/m ∧
      ∃ k ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
        cutMix (xa,ya,za-δ*h) (xb,yb,zb+δ*h) k = w • outerPoint d ψ θ) :
    ∃ k : C(RegularizationStrength,Time),
      ∃ θ w : C(RegularizationStrength,ℝ),
      (Continuous (fun δ => outerPoint d ψ (θ δ))) ∧
      ∀ δ : RegularizationStrength,
        |θ δ| ≤ Y/m ∧ (k δ : ℝ) ∈ Ioo (0:ℝ) 1 ∧ w δ ∈ Ioo (0:ℝ) 1 ∧
        cutMix (xa,ya,za-(δ:ℝ)*h) (xb,yb,zb+(δ:ℝ)*h) (k δ) =
          w δ • outerPoint d ψ (θ δ) ∧
        (∀ θ' k' w' : ℝ, k' ∈ Icc (0:ℝ) 1 →
          cutMix (xa,ya,za-(δ:ℝ)*h) (xb,yb,zb+(δ:ℝ)*h) k' =
            w' • outerPoint d ψ θ' → k' = (k δ : ℝ) ∧ θ' = θ δ ∧ w' = w δ) := by
  let X := cutLinear xa xb
  let W := cutLinear ya yb
  let S (k : Time) := W k / X k
  have xx (k : Time) : X k ∈ Icc m M := cutLinear_bounds xA xB k.2
  have xp (k : Time) : 0 < X k := hm.trans_le (xx k).1
  have sy (k : Time) : |S k| ≤ Y/m := by
    have yy : |W k| ≤ Y := abs_le.mpr
      (cutLinear_bounds (abs_le.mp yA) (abs_le.mp yB) k.2)
    dsimp [S]
    rw [abs_div,abs_of_pos (xp k)]
    exact div_le_div₀ hY yy hm (xx k).1
  have sd (k : Time) : S k ∈ Icc (-η) η := abs_le.mp ((sy k).trans small)
  have cX : Continuous (fun k : Time => X k) := by dsimp [X,cutLinear]; fun_prop
  have cW : Continuous (fun k : Time => W k) := by dsimp [W,cutLinear]; fun_prop
  have cS : Continuous S := cW.div cX (fun k => (xp k).ne')
  have cψ : ContinuousOn ψ (Icc (-η) η) := fun t ht => (diff t ht).continuousAt.continuousWithinAt
  have cp : Continuous (fun k : Time => cutPencilHeight xa xb ya yb ψ k) :=
    cX.mul (cψ.comp_continuous cS sd)
  let F (q : RegularizationStrength × Time) :=
    regularizedCutResidual xa xb ya yb za zb h ψ q.1 q.2
  have cF : Continuous F := by
    apply Continuous.sub ?_ (cp.comp continuous_snd)
    dsimp [cutLinear]
    fun_prop
  have strict (δ : RegularizationStrength) :
      StrictMonoOn (regularizedCutResidual xa xb ya yb za zb h ψ δ) (Icc 0 1) :=
    regularized_cut_residual_strictMono hp δ.2 ψ
      (cut_pencil_height_lipschitz hm hM hY hD hE xA xB yA yB small ψ diff height slope) gap
  have zeros (δ : RegularizationStrength) : ∃! k : Time, F (δ,k) = 0 := by
    obtain ⟨θ,_,k,hk,w,_,contact⟩ := contacts δ δ.2
    let k₀ : Time := ⟨k,le_of_lt hk.1,le_of_lt hk.2⟩
    have zero := (cut_contact_coordinates d ψ (xp k₀).ne' contact).2
    refine ⟨k₀,zero,?_⟩
    intro v hv
    apply Subtype.ext
    exact (strict δ).injOn v.2 k₀.2 (hv.trans zero.symm)
  obtain ⟨k,hk⟩ := continuous_unique_interval_zero F cF zeros
  let θ : C(RegularizationStrength,ℝ) := ⟨S ∘ k,cS.comp k.continuous⟩
  have tdom (δ : RegularizationStrength) : θ δ ∈ Icc (-η) η := sd (k δ)
  have dp (δ : RegularizationStrength) : 0 < d (θ δ) := hM.trans (far _ (tdom δ))
  let w : C(RegularizationStrength,ℝ) := ⟨fun δ => X (k δ)/d (θ δ),
    (cX.comp k.continuous).div (cd.comp_continuous θ.continuous tdom) (fun δ => (dp δ).ne')⟩
  have cpencil : Continuous (fun δ => outerPoint d ψ (θ δ)) := by
    have cD := cd.comp_continuous θ.continuous tdom
    have cΨ := cψ.comp_continuous θ.continuous tdom
    exact cD.prodMk ((cD.mul θ.continuous).prodMk (cD.mul cΨ))
  refine ⟨k,θ,w,cpencil,?_⟩
  intro δ
  obtain ⟨θ₀,bound,k₀,k₀in,w₀,w₀in,contact⟩ := contacts δ δ.2
  have k₀cc : k₀ ∈ Icc (0:ℝ) 1 := ⟨k₀in.1.le,k₀in.2.le⟩
  have coord := cut_contact_coordinates d ψ (xp ⟨k₀,k₀cc⟩).ne' contact
  have keq : k₀ = (k δ : ℝ) := (strict δ).injOn k₀cc (k δ).2 (coord.2.trans (hk δ).symm)
  have teq : θ₀ = θ δ := by simpa only [keq] using! coord.1
  have weq : w₀ = w δ := by
    have ex := congrArg Prod.fst contact
    change cutLinear xa xb k₀ = w₀*d θ₀ at ex
    change w₀ = X (k δ)/d (θ δ)
    apply (eq_div_iff (dp δ).ne').mpr
    simpa only [keq,teq] using! ex.symm
  refine ⟨sy (k δ),keq ▸ k₀in,weq ▸ w₀in,?_,?_⟩
  · simpa only [keq,teq,weq] using! contact
  · intro θ' k' w' kin ct
    have coords := cut_contact_coordinates d ψ (xp ⟨k',kin⟩).ne' ct
    have ek : k' = (k δ : ℝ) := (strict δ).injOn kin (k δ).2 (coords.2.trans (hk δ).symm)
    have et : θ' = θ δ := by simpa only [ek] using! coords.1
    refine ⟨ek,et,?_⟩
    have ex := congrArg Prod.fst ct
    change cutLinear xa xb k' = w'*d θ' at ex
    change w' = X (k δ)/d (θ δ)
    apply (eq_div_iff (dp δ).ne').mpr
    simpa only [ek,et] using! ex.symm

theorem symmetric_focal_cut_continuous (x y z d ψ : ℝ → ℝ) {m M C b : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hC : 0 ≤ C) (hb : 0 < b)
    (source : ∀ᶠ s in 𝓝 (0:ℝ), x s ∈ Icc m M ∧ |y s| ≤ C*s^2)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b))
    (ad : AnalyticAt ℝ d 0) (far0 : M < d 0)
    (aψ : AnalyticAt ℝ ψ 0) (order : aψ.order = 2) :
    ∃ r > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) r,
      ∃ k : C(RegularizationStrength,Time), ∃ θ w : C(RegularizationStrength,ℝ),
      (Continuous (fun δ => outerPoint d ψ (θ δ))) ∧
      ∀ δ : RegularizationStrength,
        |θ δ| ≤ C*h^2/m ∧ (k δ : ℝ) ∈ Ioo (0:ℝ) 1 ∧ w δ ∈ Ioo (0:ℝ) 1 ∧
        cutMix (sourceCut x y z (-h) δ) (sourceCut x y z h δ) (k δ) =
          w δ • outerPoint d ψ (θ δ) ∧
        (∀ θ' k' w' : ℝ, k' ∈ Icc (0:ℝ) 1 →
          cutMix (sourceCut x y z (-h) δ) (sourceCut x y z h δ) k' =
            w' • outerPoint d ψ θ' → k' = (k δ : ℝ) ∧ θ' = θ δ ∧ w' = w δ) := by
  obtain ⟨η₀,η₀p,D,Dp,E,Ep,ψdiff,ψheight,ψslope⟩ :=
    quadratic_pencil_differential_bounds aψ order
  have dne : ∀ᶠ t in 𝓝 (0:ℝ), M < d t :=
    (tendsto_order.mp ad.continuousAt.tendsto).1 M far0
  obtain ⟨ρ,ρp,hρ⟩ := Metric.mem_nhds_iff.mp (dne.and ad.eventually_continuousAt)
  let η := min η₀ (ρ/2)
  have ηp : 0 < η := lt_min η₀p (half_pos ρp)
  have inψ {t : ℝ} (ht : t ∈ Icc (-η) η) : t ∈ Icc (-η₀) η₀ :=
    abs_le.mp ((abs_le.mpr ht).trans (min_le_left _ _))
  have ind {t : ℝ} (ht : t ∈ Icc (-η) η) : t ∈ Metric.ball (0:ℝ) ρ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self ρp))
  have far : ∀ t ∈ Icc (-η) η, M < d t := fun t ht => (hρ (ind ht)).1
  have cd : ContinuousOn d (Icc (-η) η) := fun t ht => (hρ (ind ht)).2.continuousWithinAt
  have diff : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ ψ t := fun t ht => ψdiff t (inψ ht)
  have height : ∀ t ∈ Icc (-η) η, |ψ t| ≤ D*t^2 := fun t ht => ψheight t (inψ ht)
  have slope : ∀ t ∈ Icc (-η) η, |deriv ψ t| ≤ E*|t| := fun t ht => ψslope t (inψ ht)
  have cψ : ContinuousOn ψ (Icc (-η) η) := fun t ht => (diff t ht).continuousAt.continuousWithinAt
  obtain ⟨r₀,r₀p,existsContact⟩ := symmetric_focal_cut_exists x y z d ψ
    hm hM hC Dp.le hb ηp source jet height far cψ
  let Q := (2*M*D/m^2+4*M^2*E/m^3)*C^2
  have Qn : 0 ≤ Q := by dsimp [Q]; positivity
  have signs := regularized_height_sign z hb (C := 1) zero_le_one
    (D := Q+1) (by positivity) jet
  have slopeSmall : ∀ᶠ s in 𝓝 (0:ℝ), C*s^2/m < η :=
    (show ContinuousAt (fun s : ℝ => C*s^2/m) 0 by fun_prop).tendsto.eventually_lt_const
      (by simpa using! ηp)
  obtain ⟨r₁,r₁p,win⟩ := Metric.mem_nhds_iff.mp
    ((source.and slopeSmall).and (eventually_nhdsWithin_iff.mp signs))
  refine ⟨min r₀ r₁,lt_min r₀p r₁p,?_⟩
  intro h hh
  have near : |h| < r₁ := by rw [abs_of_pos hh.1]; exact hh.2.trans_le (min_le_right _ _)
  have pos := win (show h ∈ Metric.ball (0:ℝ) r₁ by simpa [Metric.mem_ball,Real.dist_eq] using! near)
  have neg := win (show -h ∈ Metric.ball (0:ℝ) r₁ by simpa [Metric.mem_ball,Real.dist_eq] using! near)
  let H := (Q+1)*h^4
  have Hn : 0 ≤ H := by dsimp [H]; positivity
  have upper : H < z h := by
    have sg := pos.2 hh.1.ne' (h^2) H 0
      (by simp [abs_of_nonneg (sq_nonneg h)])
      (by simp [H,abs_of_nonneg Hn,←pow_mul]) (by norm_num)
    have := pos_of_mul_pos_right sg hh.1.le
    simpa only [zero_mul,add_zero,sub_pos] using! this
  have lower : z (-h) < -H := by
    have sg := neg.2 (neg_ne_zero.mpr hh.1.ne') ((-h)^2) (-H) 0
      (by simp [abs_of_nonneg (sq_nonneg (-h))])
      (by simp [H,abs_of_nonneg Hn,←pow_mul]) (by norm_num)
    have := neg_of_mul_pos_right sg (neg_nonpos.mpr hh.1.le)
    simpa only [zero_mul,add_zero,sub_neg] using! this
  have gap : (2*M*D/m^2+4*M^2*E/m^3)*(C*h^2)^2 < z h-z (-h) := by
    have equal : (2*M*D/m^2+4*M^2*E/m^3)*(C*h^2)^2 = Q*h^4 := by dsimp [Q]; ring
    have less : Q*h^4 ≤ H := by dsimp [H]; nlinarith [pow_nonneg hh.1.le 4]
    rw [equal]
    linarith
  have contacts : ∀ δ : ℝ, 0 ≤ δ → ∃ θ, |θ| ≤ C*h^2/m ∧
      ∃ k ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
        cutMix (x (-h),y (-h),z (-h)-δ*h) (x h,y h,z h+δ*h) k = w • outerPoint d ψ θ := by
    intro δ hd
    obtain ⟨θ,ht,k,hk,w,hw,ct,_,_⟩ := existsContact h
      ⟨hh.1,hh.2.trans_le (min_le_left _ _)⟩ δ hd
    exact ⟨θ,ht,k,hk,w,hw,by simpa [sourceCut,mul_neg,sub_eq_add_neg] using! ct⟩
  obtain ⟨k,θ,w,cp,hall⟩ := regularized_cut_continuation hm hM hh.1
    (show 0 ≤ C*h^2 by positivity) Dp.le Ep.le neg.1.1.1 pos.1.1.1
    (by simpa using! neg.1.1.2) pos.1.1.2 pos.1.2.le d ψ cd far diff height slope gap contacts
  refine ⟨k,θ,w,cp,?_⟩
  intro δ
  simpa only [sourceCut,mul_neg,sub_eq_add_neg] using! hall δ

end Trefoil.MovingFocus
