import TrexagonCompat
import NondevelopableComparisonChart

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem actual_source_chord_sections_scaled_small_radii
    (x y z Ax Ay Az Bx By Bz : ℝ → ℝ) {j p o b q l d R scale : ℝ}
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (dyj : deriv y j=l) (ln : l≠0)
    (a0 : Ax 0=o) (ay0 : Ay 0=0) (az0 : Az 0=0)
    (b0 : Bx 0=b) (by0 : By 0=0) (bz0 : Bz 0=0)
    (aX : ContinuousAt Ax 0) (aY : ContinuousAt Ay 0) (aZ : ContinuousAt Az 0)
    (bX : ContinuousAt Bx 0) (bY : ContinuousAt By 0) (bZ : ContinuousAt Bz 0)
    (gap : b-o≠0) (fraction : q∈Ioo 0 1) (whereP : p=(1-q)*o+q*b) (Rp : 0<R) (scale_pos : 0<scale) :
    ∃ δ > (0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/l)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) v)
          (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝 (0:ℝ),
        (∀ v, |f h v-q|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, ((1-f h v)*Ax h+f h v*Bx h)+
          ((1-deriv x j)/l)*((1-f h v)*Ay h+f h v*By h)=p+r*(2*(v:ℝ)-1)) ∧
        (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*l) (scale*d) p s v‖<1 ∧
          ‖chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) v‖<1) ∧
        0<(chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) 0-
          sourceGraph y z cy.continuous cz.continuous (scale*l) (scale*d) p s 0).re ∧
        (chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) 1-
          sourceGraph y z cy.continuous cz.continuous (scale*l) (scale*d) p s 1).re<0 := by
  let m := (1-deriv x j)/l
  obtain ⟨e,eval,js,pt,ej,du⟩ := source_longitudinal_section x y cx cy xj yj dyj ln
  let den (h : ℝ) := (Bx h+m*By h)-(Ax h+m*Ay h)
  let frac (w : ℝ × ℝ) := (w.2-(Ax w.1+m*Ay w.1))/den w.1
  have den0 : den 0=b-o := by simp [den,a0,b0,ay0,by0]
  have denc : ContinuousAt den 0 := (bX.add (bY.const_mul m)).sub (aX.add (aY.const_mul m))
  have frac0 : frac (0,p)=q := by
    dsimp [frac]
    rw [den0,a0,ay0]
    simp only [mul_zero,add_zero]
    apply (div_eq_iff gap).mpr
    rw [whereP]
    ring
  have cfrac : ContinuousAt frac (0,p) :=
    (continuousAt_snd.sub ((aX.comp (f:=fun w : ℝ × ℝ => w.1) (x:=(0,p)) continuousAt_fst).add
      ((aY.comp (f:=fun w : ℝ × ℝ => w.1) (x:=(0,p)) continuousAt_fst).const_mul m))).div
      (denc.comp (f:=fun w : ℝ × ℝ => w.1) (x:=(0,p)) continuousAt_fst) (den0 ▸ gap)
  have cfrac' (τ : ℝ) : ContinuousAt (fun h => frac (h,τ)) 0 :=
    (continuousAt_const.sub (aX.add (aY.const_mul m))).div denc (den0 ▸ gap)
  let src (τ : ℝ) := comparisonScreen (scale*l) (scale*d) p (y (e.symm τ)) (z (e.symm τ))
  let ret (w : ℝ × ℝ) := comparisonScreen (scale*l) (scale*d) p
    ((1-frac w)*Ay w.1+frac w*By w.1) ((1-frac w)*Az w.1+frac w*Bz w.1)
  have screenContinuous : Continuous (fun v : ℝ × ℝ => comparisonScreen (scale*l) (scale*d) p v.1 v.2) := by
    dsimp [comparisonScreen]
    fun_prop
  have cs : ContinuousAt src p := by
    have hcomp := screenContinuous.continuousAt.comp
      ((cy.continuous.continuousAt.comp du.continuousAt).prodMk
        (cz.continuous.continuousAt.comp du.continuousAt))
    exact hcomp
  have cr : ContinuousAt ret (0,p) := by
    have A (f : ℝ → ℝ) (cf : ContinuousAt f 0) : ContinuousAt (fun w : ℝ × ℝ => f w.1) (0,p) :=
      cf.comp (f:=fun w : ℝ × ℝ => w.1) (x:=(0,p)) continuousAt_fst
    have hcomp := screenContinuous.continuousAt.comp
      (((((continuousAt_const (y := (1:ℝ))).sub cfrac).mul (A Ay aY)).add (cfrac.mul (A By bY))).prodMk
        ((((continuousAt_const (y := (1:ℝ))).sub cfrac).mul (A Az aZ)).add (cfrac.mul (A Bz bZ))))
    exact hcomp
  have cr' (τ : ℝ) : ContinuousAt (fun h => ret (h,τ)) 0 := by
    have cf := cfrac' τ
    have hcomp := screenContinuous.continuousAt.comp
      (((((continuousAt_const (y := (1:ℝ))).sub cf).mul aY).add (cf.mul bY)).prodMk
        ((((continuousAt_const (y := (1:ℝ))).sub cf).mul aZ).add (cf.mul bZ)))
    exact hcomp
  have src0 : src p=0 := by simp [src,ej,yj,zj,comparisonScreen]
  have ret0 (τ : ℝ) : ret (0,τ)=0 := by simp [ret,ay0,az0,by0,bz0,comparisonScreen]
  have nearSource : ∀ᶠ τ in 𝓝 p, τ∈e.target ∧ |e.symm τ-j|<R ∧ ‖src τ‖<1 := by
    have p0 : e.symm p∈Metric.ball j R := by simp [ej,Rp]
    have sp : ‖src p‖<1 := by simp [src0]
    filter_upwards [e.open_target.mem_nhds pt,
      du.continuousAt.eventually (Metric.isOpen_ball.mem_nhds p0),
      cs.norm.eventually (isOpen_Iio.mem_nhds sp)] with τ target close small
    exact ⟨target,by simpa [Metric.mem_ball,Real.dist_eq] using! close,small⟩
  have nearFrac : ∀ᶠ w in 𝓝 (0,p), |frac w-q|<R ∧ frac w∈Ioo 0 1 := by
    have q0 : frac (0,p)∈Metric.ball q R := by simp [frac0,Rp]
    filter_upwards [cfrac.eventually (Metric.isOpen_ball.mem_nhds q0),
      cfrac.eventually (isOpen_Ioo.mem_nhds (frac0.symm ▸ fraction))] with w close inside
    exact ⟨by simpa [Metric.mem_ball,Real.dist_eq] using! close,inside⟩
  have all : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,p),
      w.2∈e.target ∧ |e.symm w.2-j|<R ∧ ‖src w.2‖<1 ∧
      |frac w-q|<R ∧ frac w∈Ioo 0 1 ∧ den w.1≠0 ∧ ‖ret w‖<1 := by
    have dn : den 0≠0 := den0 ▸ gap
    have rn : ‖ret (0,p)‖<1 := by simp [ret0]
    filter_upwards [continuousAt_snd.tendsto.eventually nearSource,nearFrac,
      (denc.comp (f:=fun w : ℝ × ℝ => w.1) (x:=(0,p)) continuousAt_fst).eventually (isOpen_ne.mem_nhds dn),
      cr.norm.eventually (isOpen_Iio.mem_nhds rn)] with w source fq dn rn
    exact ⟨source.1,source.2.1,source.2.2,fq.1,fq.2,dn,rn⟩
  obtain ⟨ε,εp,εgood⟩ := Metric.mem_nhds_iff.mp all
  have dy : HasDerivAt (fun s : ℝ => (scale*l)*y (e.symm (p+s))) (scale*l^2) 0 := by
    have shift : HasDerivAt (fun s : ℝ => p+s) 1 0 := by
      simpa using! (hasDerivAt_id (0:ℝ)).const_add p
    have invD : HasDerivAt e.symm 1 (p+0) := by simpa using! du.hasDerivAt
    have inv := invD.comp (h := fun s : ℝ => p+s) 0 shift
    have yD : HasDerivAt y l (e.symm (p+0)) := by
      simpa [ej,dyj] using! (cy.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=j)
    have hderiv := (yD.comp (h := fun s : ℝ => e.symm (p+s)) 0 inv).const_mul (scale*l)
    convert! hderiv using 1 <;> ring
  have sy := two_sided_derivative_sign
    (show (scale*l)*y (e.symm (p+0))=0 by simp [ej,yj]) (mul_pos scale_pos (sq_pos_of_ne_zero ln)) dy
  obtain ⟨η,ηp,ηgood⟩ := Metric.mem_nhds_iff.mp sy
  refine ⟨min ε η,lt_min εp ηp,?_⟩
  intro r hr
  have rp : 0<r := hr.1
  have re : r<ε := hr.2.trans_le (min_le_left ε η)
  have rn : r<η := hr.2.trans_le (min_le_right ε η)
  let station : C(Time,ℝ) := ⟨fun v => p+r*(2*(v:ℝ)-1),by fun_prop⟩
  have bound (v : Time) : |station v-p|≤r := by
    rw [abs_le]
    dsimp [station]
    constructor <;> nlinarith [v.property.1,v.property.2]
  have good {h : ℝ} (hh : |h|<ε) (v : Time) := εgood
    (show (h,station v)∈Metric.ball (0,p) ε by
      simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using!
        (show |h|<ε ∧ |station v-p|<ε from ⟨hh,(bound v).trans_lt re⟩))
  have zeroSmall : |(0:ℝ)|<ε := by simpa using! εp
  let s : C(Time,ℝ) := ⟨fun v => e.symm (station v),
    e.continuousOn_symm.comp_continuous station.continuous (fun v => (good zeroSmall v).1)⟩
  have left0 : 0<(ret (0,station 0)-src (station 0)).re := by
    rw [ret0,zero_sub,Complex.neg_re]
    simp only [src,comparisonScreen_re]
    have h := ηgood (show -r∈Metric.ball (0:ℝ) η by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos rp] using! rn)
      (neg_ne_zero.mpr rp.ne')
    have es : station 0=p+(-r) := by norm_num [station]
    rw [es]
    nlinarith
  have right0 : (ret (0,station 1)-src (station 1)).re<0 := by
    rw [ret0,zero_sub,Complex.neg_re]
    simp only [src,comparisonScreen_re]
    have h := ηgood (show r∈Metric.ball (0:ℝ) η by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos rp] using! rn) rp.ne'
    have es : station 1=p+r := by norm_num [station]
    rw [es]
    nlinarith
  have cLeft : ContinuousAt (fun h => (ret (h,station 0)-src (station 0)).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((cr' (station 0)).sub continuousAt_const)
  have cRight : ContinuousAt (fun h => (ret (h,station 1)-src (station 1)).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((cr' (station 1)).sub continuousAt_const)
  let family (h : ℝ) : C(Time,ℝ) :=
    ⟨fun v => frac (h,station v),by dsimp [frac]; fun_prop⟩
  refine ⟨s,fun v => (good zeroSmall v).2.1,?_,family,?_,?_⟩
  · intro v
    have eR := e.right_inv ((good zeroSmall v).1)
    rw [eval] at eR
    exact eR
  · intro v
    simpa only [ret0] using! (cr' (station v)).tendsto
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) εp,
      cLeft.eventually ((isOpen_Ioi (a := (0:ℝ))).mem_nhds left0),
      cRight.eventually ((isOpen_Iio (a := (0:ℝ))).mem_nhds right0)] with h hh left right
    have small : |h|<ε := by simpa [Metric.mem_ball,Real.dist_eq] using! hh
    refine ⟨fun v => ⟨(good small v).2.2.2.1,(good small v).2.2.2.2.1⟩,?_,?_,left,right⟩
    · intro v
      have nz := (good small v).2.2.2.2.2.1
      change (1-frac (h,station v))*Ax h+frac (h,station v)*Bx h+
        m*((1-frac (h,station v))*Ay h+frac (h,station v)*By h)=station v
      dsimp [frac]
      field_simp [nz]
      dsimp [den]
      ring
    · intro v
      exact ⟨(good small v).2.2.1,(good small v).2.2.2.2.2.2⟩

theorem actual_source_chord_sections_scaled_family
    (x y z Ax Ay Az Bx By Bz : ℝ → ℝ) {j p o b q l d R scale : ℝ}
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (dyj : deriv y j=l) (ln : l≠0)
    (a0 : Ax 0=o) (ay0 : Ay 0=0) (az0 : Az 0=0)
    (b0 : Bx 0=b) (by0 : By 0=0) (bz0 : Bz 0=0)
    (aX : ContinuousAt Ax 0) (aY : ContinuousAt Ay 0) (aZ : ContinuousAt Az 0)
    (bX : ContinuousAt Bx 0) (bY : ContinuousAt By 0) (bZ : ContinuousAt Bz 0)
    (gap : b-o≠0) (fraction : q∈Ioo 0 1) (whereP : p=(1-q)*o+q*b) (Rp : 0<R) (scale_pos : 0<scale) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/l)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) v)
          (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝 (0:ℝ),
        (∀ v, |f h v-q|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, ((1-f h v)*Ax h+f h v*Bx h)+
          ((1-deriv x j)/l)*((1-f h v)*Ay h+f h v*By h)=p+r*(2*(v:ℝ)-1)) ∧
        (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*l) (scale*d) p s v‖<1 ∧
          ‖chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) v‖<1) ∧
        0<(chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) 0-
          sourceGraph y z cy.continuous cz.continuous (scale*l) (scale*d) p s 0).re ∧
        (chordGraph (Ay h) (Az h) (By h) (Bz h) (scale*l) (scale*d) p (f h) 1-
          sourceGraph y z cy.continuous cz.continuous (scale*l) (scale*d) p s 1).re<0 := by
  obtain ⟨δ,δp,atR⟩ := actual_source_chord_sections_scaled_small_radii
    x y z Ax Ay Az Bx By Bz cx cy cz xj yj zj dyj ln
    a0 ay0 az0 b0 by0 bz0 aX aY aZ bX bY bZ gap fraction whereP Rp scale_pos
  exact ⟨δ/2,half_pos δp,atR (δ/2) ⟨half_pos δp,half_lt_self δp⟩⟩

theorem actual_source_chord_sections_family
    (x y z Ax Ay Az Bx By Bz : ℝ → ℝ) {j p o b q l d R : ℝ}
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (dyj : deriv y j=l) (ln : l≠0)
    (a0 : Ax 0=o) (ay0 : Ay 0=0) (az0 : Az 0=0)
    (b0 : Bx 0=b) (by0 : By 0=0) (bz0 : Bz 0=0)
    (aX : ContinuousAt Ax 0) (aY : ContinuousAt Ay 0) (aZ : ContinuousAt Az 0)
    (bX : ContinuousAt Bx 0) (bY : ContinuousAt By 0) (bZ : ContinuousAt Bz 0)
    (gap : b-o≠0) (fraction : q∈Ioo 0 1) (whereP : p=(1-q)*o+q*b) (Rp : 0<R) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/l)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph (Ay h) (Az h) (By h) (Bz h) l d p (f h) v)
          (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝 (0:ℝ),
        (∀ v, |f h v-q|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, ((1-f h v)*Ax h+f h v*Bx h)+
          ((1-deriv x j)/l)*((1-f h v)*Ay h+f h v*By h)=p+r*(2*(v:ℝ)-1)) ∧
        (∀ v, ‖sourceGraph y z cy.continuous cz.continuous l d p s v‖<1 ∧
          ‖chordGraph (Ay h) (Az h) (By h) (Bz h) l d p (f h) v‖<1) ∧
        0<(chordGraph (Ay h) (Az h) (By h) (Bz h) l d p (f h) 0-
          sourceGraph y z cy.continuous cz.continuous l d p s 0).re ∧
        (chordGraph (Ay h) (Az h) (By h) (Bz h) l d p (f h) 1-
          sourceGraph y z cy.continuous cz.continuous l d p s 1).re<0 := by
  simpa only [one_mul] using! actual_source_chord_sections_scaled_family (scale:=1)
    x y z Ax Ay Az Bx By Bz cx cy cz xj yj zj dyj ln
    a0 ay0 az0 b0 by0 bz0 aX aY aZ bX bY bZ gap fraction whereP Rp zero_lt_one

theorem actual_source_chord_sections
    (x y z Ax Ay Az Bx By Bz : ℝ → ℝ) {j p o b q l d R : ℝ}
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (dyj : deriv y j=l) (ln : l≠0)
    (a0 : Ax 0=o) (ay0 : Ay 0=0) (az0 : Az 0=0)
    (b0 : Bx 0=b) (by0 : By 0=0) (bz0 : Bz 0=0)
    (aX : ContinuousAt Ax 0) (aY : ContinuousAt Ay 0) (aZ : ContinuousAt Az 0)
    (bX : ContinuousAt Bx 0) (bY : ContinuousAt By 0) (bZ : ContinuousAt Bz 0)
    (gap : b-o≠0) (fraction : q∈Ioo 0 1) (whereP : p=(1-q)*o+q*b) (Rp : 0<R) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/l)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      ∀ᶠ h in 𝓝 (0:ℝ), ∃ f : C(Time,ℝ),
        (∀ v, |f v-q|<R ∧ f v∈Ioo 0 1) ∧
        (∀ v, ((1-f v)*Ax h+f v*Bx h)+
          ((1-deriv x j)/l)*((1-f v)*Ay h+f v*By h)=p+r*(2*(v:ℝ)-1)) ∧
        (∀ v, ‖sourceGraph y z cy.continuous cz.continuous l d p s v‖<1 ∧
          ‖chordGraph (Ay h) (Az h) (By h) (Bz h) l d p f v‖<1) ∧
        0<(chordGraph (Ay h) (Az h) (By h) (Bz h) l d p f 0-
          sourceGraph y z cy.continuous cz.continuous l d p s 0).re ∧
        (chordGraph (Ay h) (Az h) (By h) (Bz h) l d p f 1-
          sourceGraph y z cy.continuous cz.continuous l d p s 1).re<0 := by
  obtain ⟨r,rp,s,near,station,f,_limit,all⟩ := actual_source_chord_sections_family
    x y z Ax Ay Az Bx By Bz cx cy cz xj yj zj dyj ln
    a0 ay0 az0 b0 by0 bz0 aX aY aZ bX bY bZ gap fraction whereP Rp
  exact ⟨r,rp,s,near,station,all.mono (fun h data => ⟨f h,data⟩)⟩

end
end Trefoil.Nondevelopable
