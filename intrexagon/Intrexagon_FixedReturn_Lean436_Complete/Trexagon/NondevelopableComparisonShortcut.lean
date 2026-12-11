import TrexagonCompat
import NondevelopableComparisonTangle

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

private theorem translated_strict_derivative (f : ℝ → ℝ) (cf : ContDiff ℝ 1 f) (t : ℝ) :
    HasStrictDerivAt (fun h => f (t+h)) (deriv f t) 0 := by
  have D : HasStrictDerivAt f (deriv f t) (t+0) := by
    simpa using! cf.contDiffAt.hasStrictDerivAt_deriv (x:=t) (by norm_num)
  simpa using! D.scomp 0 ((hasStrictDerivAt_id (0:ℝ)).const_add t)

theorem shortcut_projection_sign (x y z : ℝ → ℝ) {t j p lj ld : ℝ}
    (hp : p∈Ioo 0 1) (jn : lj≠0) (dn : ld≠0)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (dyj : deriv y j=lj) (dzj : deriv z j=p*lj)
    (dyt : deriv y t=ld) (dzt : deriv z t=ld) :
    ∃ r > (0:ℝ), ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ v g : ℝ,
      |v-j|<r → |g-p|<r →
      g*x (t+h)=x v → g*y (t+h)=y v →
      0<h*(ld*(g*z (t+h)-z v)) := by
  obtain ⟨u,f,u0,f0,_,_,_,der,r,rp,unique⟩ := projected_moving_chord_unique x y z
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun h => x (t+h)) (fun h => y (t+h)) (fun h => z (t+h))
    (o:=0) (b:=1) hp (by norm_num) jn cx cy cz xj (by ring) yj zj dyj dzj
    rfl rfl rfl (by simpa using! xt) (by simpa using! yt) (by simpa using! zt)
    (hasStrictDerivAt_const 0 0) (hasStrictDerivAt_const 0 0) (hasDerivAt_const 0 0)
    (translated_strict_derivative x cx t) (translated_strict_derivative y cy t)
    (translated_strict_derivative z cz t).hasDerivAt
  have dH : HasDerivAt (fun h => f h*z (t+h)-z (u h)) (p*ld*(1-p)) 0 := by
    convert! der using 1
    · simp
    · rw [dyt,dzt]; ring
  have signs := physical_side_sign (H:=fun h => f h*z (t+h)-z (u h)) (t:=0) hp dn
    (show f 0*z (t+0)-z (u 0)=0 by simp [zt,u0,zj]) dH
  refine ⟨r,rp,?_⟩
  filter_upwards [signs,unique.filter_mono nhdsWithin_le_nhds] with h sign unq
  intro v g hv hg hx hy
  obtain ⟨eqv,eqg⟩ := unq v g hv hg (by simpa using! hx) (by simpa using! hy)
  simpa [eqv,eqg] using! sign

theorem shortcut_local_resolution_scaled_small_radii (x y z : ℝ → ℝ) {t j p lj ld R scale : ℝ}
    (hp : p∈Ioo 0 1) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R) (scale_pos : 0<scale)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (dyj : deriv y j=lj) (dzj : deriv z j=p*lj)
    (dyt : deriv y t=ld) (dzt : deriv z t=ld) :
    ∃ δ > (0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph 0 0 (y (t+h)) (z (t+h)) (scale*lj) (scale*ld) p (f h) v)
          (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[≠] (0:ℝ),
        (∀ v, |f h v-p|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, f h v*x (t+h)+((1-deriv x j)/lj)*(f h v*y (t+h))=p+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s
        let Q := chordGraph 0 0 (y (t+h)) (z (t+h)) (scale*lj) (scale*ld) p (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (0<h))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (0<h))) (Q 1)) {0,1} := by
  obtain ⟨ρ,ρp,signs⟩ := shortcut_projection_sign x y z hp jn dn
    cx cy cz xj yj zj xt yt zt dyj dzj dyt dzt
  obtain ⟨δ,δp,atR⟩ := actual_source_chord_sections_scaled_small_radii (scale:=scale) x y z
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun h => x (t+h)) (fun h => y (t+h)) (fun h => z (t+h))
    (o:=0) (b:=1) (d:=ld) cx cy cz xj yj zj dyj jn rfl rfl rfl
    (by simpa using! xt) (by simpa using! yt) (by simpa using! zt)
    continuousAt_const continuousAt_const continuousAt_const
    (translated_strict_derivative x cx t).continuousAt
    (translated_strict_derivative y cy t).continuousAt
    (translated_strict_derivative z cz t).continuousAt (by norm_num) hp (by ring) (lt_min Rp ρp) scale_pos
  refine ⟨δ,δp,?_⟩
  intro r hr
  have rp : 0<r := hr.1
  obtain ⟨s,snear,station,family,limit,sections⟩ := atR r hr
  have base := sections.self_of_nhds
  have zeroReturn (v : Time) : chordGraph 0 0 (y (t+0)) (z (t+0)) (scale*lj) (scale*ld) p (family 0) v=0 := by
    simp [chordGraph,yt,zt,comparisonScreen]
  have leftBase : (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s 0).re<0 := by
    simpa only [zeroReturn,zero_sub,Complex.neg_re,neg_pos] using! base.2.2.2.1
  have rightBase : 0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s 1).re := by
    simpa only [zeroReturn,zero_sub,Complex.neg_re,neg_lt_zero] using! base.2.2.2.2
  refine ⟨s,fun v => (snear v).trans_le (min_le_left R ρ),station,fun v => (base.2.2.1 v).1,leftBase,rightBase,family,limit,?_⟩
  filter_upwards [signs,sections.filter_mono nhdsWithin_le_nhds] with h sign data
  let f := family h
  obtain ⟨fnear,cstation,inside,left,right⟩ := data
  refine ⟨fun v => ⟨(fnear v).1.trans_le (min_le_left R ρ),(fnear v).2⟩,
    by simpa using! cstation,fun v => (inside v).2,?_⟩
  try dsimp only
  apply crossing_with_actual_ends_and_slit _ _ _ inside left right
  intro v eq
  have ydiff : (scale*lj)*(f v*y (t+h)-y (s v))=0 := by
    simpa [chordGraph,sourceGraph,Complex.sub_re,mul_sub] using! eq
  have yEq : f v*y (t+h)=y (s v) :=
    sub_eq_zero.mp ((mul_eq_zero.mp ydiff).resolve_left (mul_ne_zero scale_pos.ne' jn))
  have xEq : f v*x (t+h)=x (s v) := by
    have st := (cstation v).trans (station v).symm
    simp only [mul_zero,zero_add] at st
    rw [yEq] at st
    linarith
  have ht := sign (s v) (f v) ((snear v).trans_le (min_le_right R ρ))
    ((fnear v).1.trans_le (min_le_right R ρ)) xEq yEq
  have imag : (chordGraph 0 0 (y (t+h)) (z (t+h)) (scale*lj) (scale*ld) p f v-
      sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s v).im =
      (scale*ld)*(f v*z (t+h)-z (s v)) := by
    simp only [Complex.sub_im,chordGraph,sourceGraph,ContinuousMap.coe_mk,
      comparisonScreen_im,mul_zero,zero_add]
    rw [yEq]
    ring
  rw [imag]
  have scaled : 0<h*((scale*ld)*(f v*z (t+h)-z (s v))) := by
    convert! mul_pos scale_pos ht using 1 <;> ring
  by_cases yes : 0<h
  · simpa [yes] using! pos_of_mul_pos_right scaled yes.le
  · simpa [yes] using! neg_of_mul_pos_right scaled (le_of_not_gt yes)

theorem shortcut_local_resolution_scaled_family (x y z : ℝ → ℝ) {t j p lj ld R scale : ℝ}
    (hp : p∈Ioo 0 1) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R) (scale_pos : 0<scale)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (dyj : deriv y j=lj) (dzj : deriv z j=p*lj)
    (dyt : deriv y t=ld) (dzt : deriv z t=ld) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph 0 0 (y (t+h)) (z (t+h)) (scale*lj) (scale*ld) p (f h) v)
          (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[≠] (0:ℝ),
        (∀ v, |f h v-p|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, f h v*x (t+h)+((1-deriv x j)/lj)*(f h v*y (t+h))=p+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) p s
        let Q := chordGraph 0 0 (y (t+h)) (z (t+h)) (scale*lj) (scale*ld) p (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (0<h))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (0<h))) (Q 1)) {0,1} := by
  obtain ⟨δ,δp,atR⟩ := shortcut_local_resolution_scaled_small_radii
    x y z hp jn dn Rp scale_pos cx cy cz xj yj zj xt yt zt dyj dzj dyt dzt
  exact ⟨δ/2,half_pos δp,atR (δ/2) ⟨half_pos δp,half_lt_self δp⟩⟩

theorem shortcut_local_resolution_family (x y z : ℝ → ℝ) {t j p lj ld R : ℝ}
    (hp : p∈Ioo 0 1) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (dyj : deriv y j=lj) (dzj : deriv z j=p*lj)
    (dyt : deriv y t=ld) (dzt : deriv z t=ld) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous lj ld p s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous lj ld p s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous lj ld p s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph 0 0 (y (t+h)) (z (t+h)) lj ld p (f h) v)
          (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[≠] (0:ℝ),
        (∀ v, |f h v-p|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, f h v*x (t+h)+((1-deriv x j)/lj)*(f h v*y (t+h))=p+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous lj ld p s
        let Q := chordGraph 0 0 (y (t+h)) (z (t+h)) lj ld p (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (0<h))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (0<h))) (Q 1)) {0,1} := by
  simpa only [one_mul] using! shortcut_local_resolution_scaled_family (scale:=1)
    x y z hp jn dn Rp zero_lt_one cx cy cz xj yj zj xt yt zt dyj dzj dyt dzt

theorem shortcut_local_resolution (x y z : ℝ → ℝ) {t j p lj ld R : ℝ}
    (hp : p∈Ioo 0 1) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xj : x j=p) (yj : y j=0) (zj : z j=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (dyj : deriv y j=lj) (dzj : deriv z j=p*lj)
    (dyt : deriv y t=ld) (dzt : deriv z t=ld) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=p+r*(2*(v:ℝ)-1)) ∧
      ∀ᶠ h in 𝓝[≠] (0:ℝ), ∃ f : C(Time,ℝ),
        (∀ v, |f v-p|<R ∧ f v∈Ioo 0 1) ∧
        (∀ v, f v*x (t+h)+((1-deriv x j)/lj)*(f v*y (t+h))=p+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous lj ld p s
        let Q := chordGraph 0 0 (y (t+h)) (z (t+h)) lj ld p f
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (0<h))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (0<h))) (Q 1)) {0,1} := by
  obtain ⟨r,rp,s,near,station,_inside,_left,_right,f,_limit,all⟩ := shortcut_local_resolution_family
    x y z hp jn dn Rp cx cy cz xj yj zj xt yt zt dyj dzj dyt dzt
  exact ⟨r,rp,s,near,station,all.mono (fun h data => ⟨f h,data⟩)⟩

end
end Trefoil.Nondevelopable
