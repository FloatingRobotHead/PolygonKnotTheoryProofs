import TrexagonCompat
import NondevelopableComparisonSections

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

theorem relative_of_common_slit (p q P Q : C(Time,ℂ)) (ends : Set Time)
    (inside : ∀ z, max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖) < 1)
    (eq : ∀ z ∈ ends, p z = P z ∧ q z = Q z) (a : ℂ)
    (slit₀ : ∀ z, a*(q z-p z) ∈ Complex.slitPlane)
    (slit₁ : ∀ z, a*(Q z-P z) ∈ Complex.slitPlane) : Tangle.Relative p q P Q ends := by
  have nz (z) := Complex.slitPlane_ne_zero (slit₀ z)
  have an : a ≠ 0 := left_ne_zero_of_mul (nz 0)
  have ca : Continuous (fun z => a*(q z-p z)) := continuous_const.mul (q.continuous.sub p.continuous)
  have cb : Continuous (fun z => a*(Q z-P z)) := continuous_const.mul (Q.continuous.sub P.continuous)
  let L : C(Time,ℂ) := ⟨fun z => Complex.log (a*(Q z-P z)) - Complex.log (a*(q z-p z)),
    (cb.clog slit₁).sub (ca.clog slit₀)⟩
  apply (Tangle.relative_iff_log p q P Q ends inside (fun z => sub_ne_zero.mp
    (right_ne_zero_of_mul (nz z))) eq).mpr
  refine ⟨L,?_,?_⟩
  · intro z
    change Complex.exp (_ - _) * _ = _
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (slit₁ z)),
      Complex.exp_log (nz z)]
    field_simp [an, right_ne_zero_of_mul (nz z)] <;> ring
  · intro z hz
    simp [L,(eq z hz).1,(eq z hz).2]

noncomputable def sideRotation («over» : Bool) : ℂ := if «over» then -Complex.I else Complex.I

theorem on_slit_of_height_test {d : ℂ} {«over» : Bool}
    (sign : d.re = 0 → if «over» then 0 < d.im else d.im < 0) :
    sideRotation «over»*d ∈ Complex.slitPlane := by
  by_cases h : d.re = 0
  · cases «over» <;> simp_all [sideRotation,Complex.mem_slitPlane_iff,Complex.mul_re]
  · cases «over» <;> simp_all [sideRotation,Complex.mem_slitPlane_iff,Complex.mul_im]

noncomputable def elbow (a m b : ℂ) : C(Time,ℂ) := by
  let l (u : Time) := max (1-2*(u:ℝ)) 0
  let r (u : Time) := max (2*(u:ℝ)-1) 0
  exact ⟨fun u => l u • a + (1-l u-r u) • m + r u • b,by dsimp [l,r]; fun_prop⟩

private theorem elbow_ends (a m b : ℂ) : elbow a m b 0 = a ∧ elbow a m b 1 = b := by
  constructor <;> norm_num [elbow]

private theorem elbow_small {a m b : ℂ} (ha : ‖a‖ < 1) (hm : ‖m‖ < 1) (hb : ‖b‖ < 1)
    (u : Time) : ‖elbow a m b u‖ < 1 := by
  have h := convex_ball (0:ℂ) 1
  by_cases lo : (u:ℝ) ≤ 1/2
  · have w : 0 ≤ 1-2*(u:ℝ) := by linarith
    have w' : 2*(u:ℝ)-1 ≤ 0 := by linarith
    have small := h (show a ∈ Metric.ball 0 1 by simpa using! ha)
      (show m ∈ Metric.ball 0 1 by simpa using! hm) w
      (show 0 ≤ 1-(1-2*(u:ℝ)) by linarith [u.property.1]) (by ring)
    simpa [elbow,max_eq_left w,max_eq_right w',Metric.mem_ball] using! small
  · have w : 1-2*(u:ℝ) ≤ 0 := by linarith
    have w' : 0 ≤ 2*(u:ℝ)-1 := by linarith
    have small := h (show m ∈ Metric.ball 0 1 by simpa using! hm)
      (show b ∈ Metric.ball 0 1 by simpa using! hb)
      (show 0 ≤ 1-(2*(u:ℝ)-1) by linarith [u.property.2]) w' (by ring)
    simpa [elbow,max_eq_right w,max_eq_left w',Metric.mem_ball] using! small

noncomputable def turnMark («over» : Bool) : ℂ := if «over» then Complex.I/2 else -Complex.I/2

theorem elbow_crossing {a b A B : ℂ} («over» : Bool)
    (left : 0 < (A-a).re) (right : (B-b).re < 0) (u : Time) :
    let d := elbow A (turnMark «over») B u - elbow a 0 b u
    (d.re = 0 ↔ (u:ℝ) = 1/2) ∧ ((u:ℝ) = 1/2 → d = turnMark «over») := by
  dsimp only
  have mid : (turnMark «over»).re = 0 := by cases «over» <;> norm_num [turnMark]
  have e : (elbow A (turnMark «over») B u - elbow a 0 b u).re =
      max (1-2*(u:ℝ)) 0 * (A-a).re + max (2*(u:ℝ)-1) 0 * (B-b).re := by
    simp [elbow,Complex.smul_re,mid,Complex.sub_re]; ring
  have atmid (m : (u:ℝ) = 1/2) :
      elbow A (turnMark «over») B u - elbow a 0 b u = turnMark «over» := by
    norm_num [elbow,m]
  refine ⟨⟨fun zero => ?_,fun m => by rw [atmid m,mid]⟩,atmid⟩
  rw [e] at zero
  rcases lt_trichotomy (u:ℝ) (1/2) with lo|equal|hi
  · have pos : 0 < 1-2*(u:ℝ) := by linarith
    simp only [max_eq_left pos.le,max_eq_right (show 2*(u:ℝ)-1≤0 by linarith),
      zero_mul,add_zero] at zero
    exact ((mul_pos pos left).ne' zero).elim
  · exact equal
  · have pos : 0 < 2*(u:ℝ)-1 := by linarith
    simp only [max_eq_right (show 1-2*(u:ℝ)≤0 by linarith),max_eq_left pos.le,
      zero_mul,zero_add] at zero
    exact ((mul_neg_of_pos_of_neg pos right).ne zero).elim

theorem crossing_with_actual_ends (p q : C(Time,ℂ)) («over» : Bool)
    (inside : ∀ u, ‖p u‖ < 1 ∧ ‖q u‖ < 1)
    (left : 0 < (q 0-p 0).re) (right : (q 1-p 1).re < 0)
    (test : ∀ u, (q u-p u).re = 0 → if «over» then 0 < (q u-p u).im else (q u-p u).im < 0) :
    Tangle.Relative p q (elbow (p 0) 0 (p 1)) (elbow (q 0) (turnMark «over») (q 1)) {0,1} := by
  have sz : ‖turnMark «over»‖ < 1 := by cases «over» <;> norm_num [turnMark,norm_div]
  apply relative_of_common_slit _ _ _ _ _ _ _ (sideRotation «over»)
    (fun z => on_slit_of_height_test (test z))
  · intro u
    apply on_slit_of_height_test
    intro zero
    obtain ⟨mid,atmid⟩ := elbow_crossing «over» left right u
    rw [atmid (mid.mp zero)]
    cases «over» <;> norm_num [turnMark]
  · intro z
    exact max_lt (max_lt (inside z).1 (inside z).2)
      (max_lt (elbow_small (inside 0).1 (by norm_num) (inside 1).1 z)
        (elbow_small (inside 0).2 sz (inside 1).2 z))
  · intro z hz
    rcases hz with h|h
    · subst z
      exact ⟨(elbow_ends ..).1.symm,(elbow_ends ..).1.symm⟩
    · obtain rfl : z = 1 := h
      exact ⟨(elbow_ends ..).2.symm,(elbow_ends ..).2.symm⟩

theorem crossing_with_actual_ends_and_slit (p q : C(Time,ℂ)) («over» : Bool)
    (inside : ∀ u, ‖p u‖ < 1 ∧ ‖q u‖ < 1)
    (left : 0 < (q 0-p 0).re) (right : (q 1-p 1).re < 0)
    (test : ∀ u, (q u-p u).re = 0 → if «over» then 0 < (q u-p u).im else (q u-p u).im < 0) :
    (∀ u, sideRotation «over»*(q u-p u)∈Complex.slitPlane) ∧
    Tangle.Relative p q (elbow (p 0) 0 (p 1)) (elbow (q 0) (turnMark «over») (q 1)) {0,1} :=
  ⟨fun u => on_slit_of_height_test (test u),crossing_with_actual_ends p q «over» inside left right test⟩

theorem chord_graph_resolution (x y z : ℝ → ℝ) (cy : Continuous y) (cz : Continuous z)
    {Ax Ay Az Bx By Bz m p li lj ld : ℝ} (jn : lj≠0) (dn : ld≠0)
    (s f : C(Time,ℝ))
    (station : ∀ v, ((1-f v)*Ax+f v*Bx)+m*((1-f v)*Ay+f v*By)=x (s v)+m*y (s v))
    (height : ∀ v, (1-f v)*Ax+f v*Bx=x (s v) → (1-f v)*Ay+f v*By=y (s v) →
      0 < -li*((1-f v)*Az+f v*Bz-z (s v)))
    (inside : ∀ v, ‖sourceGraph y z cy cz lj ld p s v‖<1 ∧
      ‖chordGraph Ay Az By Bz lj ld p f v‖<1)
    (left : 0<(chordGraph Ay Az By Bz lj ld p f 0-sourceGraph y z cy cz lj ld p s 0).re)
    (right : (chordGraph Ay Az By Bz lj ld p f 1-sourceGraph y z cy cz lj ld p s 1).re<0) :
    let P := sourceGraph y z cy cz lj ld p s
    let Q := chordGraph Ay Az By Bz lj ld p f
    (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧
    Tangle.Relative P Q (elbow (P 0) 0 (P 1))
      (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  dsimp only
  apply crossing_with_actual_ends_and_slit _ _ _ inside left right
  intro v eq
  have ydiff : lj*(((1-f v)*Ay+f v*By)-y (s v))=0 := by
    simpa [chordGraph,sourceGraph,Complex.sub_re,mul_sub] using! eq
  have yEq : (1-f v)*Ay+f v*By=y (s v) :=
    sub_eq_zero.mp ((mul_eq_zero.mp ydiff).resolve_left jn)
  have xEq : (1-f v)*Ax+f v*Bx=x (s v) := by
    have st := station v
    rw [yEq] at st
    linarith
  have ht := height v xEq yEq
  have imag : (chordGraph Ay Az By Bz lj ld p f v-sourceGraph y z cy cz lj ld p s v).im =
      ld*((1-f v)*Az+f v*Bz-z (s v)) := by
    simp only [Complex.sub_im,chordGraph,sourceGraph,ContinuousMap.coe_mk,comparisonScreen_im]
    rw [yEq]
    ring
  rw [imag]
  have bit := accessible_bit_of_height ht dn
  by_cases yes : li*ld<0
  · simpa [yes] using! bit.mpr yes
  · have nh : (1-f v)*Az+f v*Bz-z (s v)≠0 := right_ne_zero_of_mul ht.ne'
    have np : ¬0<ld*((1-f v)*Az+f v*Bz-z (s v)) := fun h => yes (bit.mp h)
    have negative := lt_of_le_of_ne (le_of_not_gt np) (mul_ne_zero dn nh)
    simpa [yes] using! negative

open private comparison_coordinate_cut_velocities from NondevelopableComparisonProjection

theorem left_private_local_resolution_scaled_small_radii (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R scale : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : 0<p) (hq : q∈Ioo 0 p) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R) (scale_pos : 0<scale)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ δ > (0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph 0 0 (y (cuts h 1-h)) (z (cuts h 1-h)) (scale*lj) (scale*ld) q (f h) v) (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ v, |f h v-q/p|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, f h v*x (cuts h 1-h)+((1-deriv x j)/lj)*(f h v*y (cuts h 1-h))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s
        let Q := chordGraph 0 0 (y (cuts h 1-h)) (z (cuts h 1-h)) (scale*lj) (scale*ld) q (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  obtain ⟨ρ,ρp,signs⟩ := left_private_projection_sign x y z c0 dc hp hq linz jn
    cx cy cz xi yi zi xj yj zj dyi dzi dyj dzj
  have xd := (comparison_coordinate_cut_velocities x cx c0 dc).2.1
  have yd := (comparison_coordinate_cut_velocities y cy c0 dc).2.1
  have zd := (comparison_coordinate_cut_velocities z cz c0 dc).2.1
  have qf : q/p∈Ioo (0:ℝ) 1 := ⟨div_pos hq.1 hp,(div_lt_one hp).mpr hq.2⟩
  obtain ⟨δ,δp,atR⟩ := actual_source_chord_sections_scaled_small_radii (scale:=scale) x y z
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun h => x (cuts h 1-h)) (fun h => y (cuts h 1-h)) (fun h => z (cuts h 1-h))
    (d:=ld) (o:=0) (b:=p) cx cy cz xj yj zj dyj jn rfl rfl rfl
    (by simp [c0,xi]) (by simp [c0,yi]) (by simp [c0,zi])
    continuousAt_const continuousAt_const continuousAt_const
    xd.continuousAt yd.continuousAt zd.continuousAt (by simpa using! hp.ne') qf
    (by field_simp [hp.ne'] <;> ring) (lt_min Rp ρp) scale_pos
  refine ⟨δ,δp,?_⟩
  intro r hr
  have rp : 0<r := hr.1
  obtain ⟨s,snear,station,family,limit,sections⟩ := atR r hr
  have base := sections.self_of_nhds
  have zeroReturn (v : Time) : chordGraph 0 0 (y (cuts 0 1-0)) (z (cuts 0 1-0)) (scale*lj) (scale*ld) q (family 0) v=0 := by
    simp [chordGraph,c0,yi,zi,comparisonScreen]
  have leftBase : (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 0).re<0 := by
    simpa only [zeroReturn,zero_sub,Complex.neg_re,neg_pos] using! base.2.2.2.1
  have rightBase : 0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 1).re := by
    simpa only [zeroReturn,zero_sub,Complex.neg_re,neg_lt_zero] using! base.2.2.2.2
  refine ⟨s,fun v => (snear v).trans_le (min_le_left R ρ),station,fun v => (base.2.2.1 v).1,leftBase,rightBase,family,limit,?_⟩
  filter_upwards [signs,sections.filter_mono nhdsWithin_le_nhds] with h sign data
  let f := family h
  obtain ⟨fnear,cstation,inside,left,right⟩ := data
  refine ⟨fun v => ⟨(fnear v).1.trans_le (min_le_left R ρ),(fnear v).2⟩,
    by simpa using! cstation,fun v => (inside v).2,?_⟩
  have bitEq : (li*(scale*ld)<0) ↔ (li*ld<0) := by
    rw [show li*(scale*ld)=scale*(li*ld) by ring]
    exact ⟨fun h => neg_of_mul_neg_right h scale_pos.le,fun h => mul_neg_of_pos_of_neg scale_pos h⟩
  have sameBit : decide (li*(scale*ld)<0)=decide (li*ld<0) := by simp only [bitEq]
  rw [←sameBit]
  apply chord_graph_resolution x y z cy.continuous cz.continuous
    (mul_ne_zero scale_pos.ne' jn) (mul_ne_zero scale_pos.ne' dn) s f
    (m:=(1-deriv x j)/lj)
  · intro v
    exact (cstation v).trans (station v).symm
  · intro v hx hy
    have sc := (snear v).trans_le (min_le_right R ρ)
    have fc := (fnear v).1.trans_le (min_le_right R ρ)
    simpa using! sign (s v) (f v) sc fc (by simpa using! hx) (by simpa using! hy)
  · exact inside
  · exact left
  · exact right

theorem left_private_local_resolution_scaled_family (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R scale : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : 0<p) (hq : q∈Ioo 0 p) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R) (scale_pos : 0<scale)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph 0 0 (y (cuts h 1-h)) (z (cuts h 1-h)) (scale*lj) (scale*ld) q (f h) v) (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ v, |f h v-q/p|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, f h v*x (cuts h 1-h)+((1-deriv x j)/lj)*(f h v*y (cuts h 1-h))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s
        let Q := chordGraph 0 0 (y (cuts h 1-h)) (z (cuts h 1-h)) (scale*lj) (scale*ld) q (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  obtain ⟨δ,δp,atR⟩ := left_private_local_resolution_scaled_small_radii
    x y z c0 dc hp hq linz jn dn Rp scale_pos
    cx cy cz xi yi zi xj yj zj dyi dzi dyj dzj
  exact ⟨δ/2,half_pos δp,atR (δ/2) ⟨half_pos δp,half_lt_self δp⟩⟩

theorem left_private_local_resolution_family (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : 0<p) (hq : q∈Ioo 0 p) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous lj ld q s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous lj ld q s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous lj ld q s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph 0 0 (y (cuts h 1-h)) (z (cuts h 1-h)) lj ld q (f h) v) (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ v, |f h v-q/p|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, f h v*x (cuts h 1-h)+((1-deriv x j)/lj)*(f h v*y (cuts h 1-h))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous lj ld q s
        let Q := chordGraph 0 0 (y (cuts h 1-h)) (z (cuts h 1-h)) lj ld q (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  simpa only [one_mul] using! left_private_local_resolution_scaled_family (scale:=1)
    x y z c0 dc hp hq linz jn dn Rp zero_lt_one
    cx cy cz xi yi zi xj yj zj dyi dzi dyj dzj

theorem right_private_local_resolution_scaled_small_radii (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R scale : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : p<1) (hq : q∈Ioo p 1) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R) (scale_pos : 0<scale)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ δ > (0:ℝ), ∀ r∈Ioo (0:ℝ) δ, ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph (y (cuts h 1+h)) (z (cuts h 1+h))
          (y (cuts h 0)) (z (cuts h 0)) (scale*lj) (scale*ld) q (f h) v) (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ v, |f h v-(q-p)/(1-p)|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, (1-f h v)*x (cuts h 1+h)+f h v*x (cuts h 0)+
          ((1-deriv x j)/lj)*((1-f h v)*y (cuts h 1+h)+f h v*y (cuts h 0))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s
        let Q := chordGraph (y (cuts h 1+h)) (z (cuts h 1+h))
          (y (cuts h 0)) (z (cuts h 0)) (scale*lj) (scale*ld) q (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  obtain ⟨ρ,ρp,signs⟩ := right_private_projection_sign x y z c0 dc hp hq linz jn
    cx cy cz xi yi zi xt yt zt xj yj zj dyi dzi dyj dzj
  have xd := comparison_coordinate_cut_velocities x cx c0 dc
  have yd := comparison_coordinate_cut_velocities y cy c0 dc
  have zd := comparison_coordinate_cut_velocities z cz c0 dc
  have den : 0<1-p := sub_pos.mpr hp
  have qf : (q-p)/(1-p)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hq.1) den,(div_lt_one den).mpr (by linarith [hq.2])⟩
  obtain ⟨δ,δp,atR⟩ := actual_source_chord_sections_scaled_small_radii (scale:=scale) x y z
    (fun h => x (cuts h 1+h)) (fun h => y (cuts h 1+h)) (fun h => z (cuts h 1+h))
    (fun h => x (cuts h 0)) (fun h => y (cuts h 0)) (fun h => z (cuts h 0))
    (d:=ld) (o:=p) (b:=1) cx cy cz xj yj zj dyj jn
    (by simp [c0,xi]) (by simp [c0,yi]) (by simp [c0,zi])
    (by simp [c0,xt]) (by simp [c0,yt]) (by simp [c0,zt])
    xd.2.2.continuousAt yd.2.2.continuousAt zd.2.2.continuousAt
    xd.1.continuousAt yd.1.continuousAt zd.1.continuousAt den.ne' qf
    (by field_simp [den.ne'] <;> ring) (lt_min Rp ρp) scale_pos
  refine ⟨δ,δp,?_⟩
  intro r hr
  have rp : 0<r := hr.1
  obtain ⟨s,snear,station,family,limit,sections⟩ := atR r hr
  have base := sections.self_of_nhds
  have zeroReturn (v : Time) : chordGraph (y (cuts 0 1+0)) (z (cuts 0 1+0))
      (y (cuts 0 0)) (z (cuts 0 0)) (scale*lj) (scale*ld) q (family 0) v=0 := by
    simp [chordGraph,c0,yi,zi,yt,zt,comparisonScreen]
  have leftBase : (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 0).re<0 := by
    simpa only [zeroReturn,zero_sub,Complex.neg_re,neg_pos] using! base.2.2.2.1
  have rightBase : 0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 1).re := by
    simpa only [zeroReturn,zero_sub,Complex.neg_re,neg_lt_zero] using! base.2.2.2.2
  refine ⟨s,fun v => (snear v).trans_le (min_le_left R ρ),station,fun v => (base.2.2.1 v).1,leftBase,rightBase,family,limit,?_⟩
  filter_upwards [signs,sections.filter_mono nhdsWithin_le_nhds] with h sign data
  let f := family h
  obtain ⟨fnear,cstation,inside,left,right⟩ := data
  refine ⟨fun v => ⟨(fnear v).1.trans_le (min_le_left R ρ),(fnear v).2⟩,cstation,fun v => (inside v).2,?_⟩
  have bitEq : (li*(scale*ld)<0) ↔ (li*ld<0) := by
    rw [show li*(scale*ld)=scale*(li*ld) by ring]
    exact ⟨fun h => neg_of_mul_neg_right h scale_pos.le,fun h => mul_neg_of_pos_of_neg scale_pos h⟩
  have sameBit : decide (li*(scale*ld)<0)=decide (li*ld<0) := by simp only [bitEq]
  rw [←sameBit]
  apply chord_graph_resolution x y z cy.continuous cz.continuous
    (mul_ne_zero scale_pos.ne' jn) (mul_ne_zero scale_pos.ne' dn) s f
    (m:=(1-deriv x j)/lj)
  · intro v
    exact (cstation v).trans (station v).symm
  · intro v hx hy
    exact sign (s v) (f v) ((snear v).trans_le (min_le_right R ρ))
      ((fnear v).1.trans_le (min_le_right R ρ)) hx hy
  · exact inside
  · exact left
  · exact right

theorem right_private_local_resolution_scaled_family (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R scale : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : p<1) (hq : q∈Ioo p 1) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R) (scale_pos : 0<scale)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph (y (cuts h 1+h)) (z (cuts h 1+h))
          (y (cuts h 0)) (z (cuts h 0)) (scale*lj) (scale*ld) q (f h) v) (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ v, |f h v-(q-p)/(1-p)|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, (1-f h v)*x (cuts h 1+h)+f h v*x (cuts h 0)+
          ((1-deriv x j)/lj)*((1-f h v)*y (cuts h 1+h)+f h v*y (cuts h 0))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous (scale*lj) (scale*ld) q s
        let Q := chordGraph (y (cuts h 1+h)) (z (cuts h 1+h))
          (y (cuts h 0)) (z (cuts h 0)) (scale*lj) (scale*ld) q (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  obtain ⟨δ,δp,atR⟩ := right_private_local_resolution_scaled_small_radii
    x y z c0 dc hp hq linz jn dn Rp scale_pos
    cx cy cz xi yi zi xt yt zt xj yj zj dyi dzi dyj dzj
  exact ⟨δ/2,half_pos δp,atR (δ/2) ⟨half_pos δp,half_lt_self δp⟩⟩

theorem right_private_local_resolution_family (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : p<1) (hq : q∈Ioo p 1) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      (∀ v, ‖sourceGraph y z cy.continuous cz.continuous lj ld q s v‖<1) ∧
      (sourceGraph y z cy.continuous cz.continuous lj ld q s 0).re<0 ∧
      0<(sourceGraph y z cy.continuous cz.continuous lj ld q s 1).re ∧
      ∃ f : ℝ → C(Time,ℝ),
        (∀ v, Tendsto (fun h => chordGraph (y (cuts h 1+h)) (z (cuts h 1+h))
          (y (cuts h 0)) (z (cuts h 0)) lj ld q (f h) v) (𝓝 0) (𝓝 0)) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∀ v, |f h v-(q-p)/(1-p)|<R ∧ f h v∈Ioo 0 1) ∧
        (∀ v, (1-f h v)*x (cuts h 1+h)+f h v*x (cuts h 0)+
          ((1-deriv x j)/lj)*((1-f h v)*y (cuts h 1+h)+f h v*y (cuts h 0))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous lj ld q s
        let Q := chordGraph (y (cuts h 1+h)) (z (cuts h 1+h))
          (y (cuts h 0)) (z (cuts h 0)) lj ld q (f h)
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  simpa only [one_mul] using! right_private_local_resolution_scaled_family (scale:=1)
    x y z c0 dc hp hq linz jn dn Rp zero_lt_one
    cx cy cz xi yi zi xt yt zt xj yj zj dyi dzi dyj dzj

theorem left_private_local_resolution (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : 0<p) (hq : q∈Ioo 0 p) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ f : C(Time,ℝ),
        (∀ v, |f v-q/p|<R ∧ f v∈Ioo 0 1) ∧
        (∀ v, f v*x (cuts h 1-h)+((1-deriv x j)/lj)*(f v*y (cuts h 1-h))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous lj ld q s
        let Q := chordGraph 0 0 (y (cuts h 1-h)) (z (cuts h 1-h)) lj ld q f
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  obtain ⟨r,rp,s,near,station,_inside,_left,_right,f,_limit,all⟩ := left_private_local_resolution_family
    x y z c0 dc hp hq linz jn dn Rp
    cx cy cz xi yi zi xj yj zj dyi dzi dyj dzj
  exact ⟨r,rp,s,near,station,all.mono (fun h data => ⟨f h,data⟩)⟩

theorem right_private_local_resolution (x y z : ℝ → ℝ) {cuts : ℝ → Space}
    {t i j p q li lj ld R : ℝ}
    (c0 : cuts 0 = !₂[t,i,p]) (dc : HasStrictDerivAt cuts 0 0)
    (hp : p<1) (hq : q∈Ioo p 1) (linz : li≠0) (jn : lj≠0) (dn : ld≠0) (Rp : 0<R)
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y) (cz : ContDiff ℝ 1 z)
    (xi : x i=p) (yi : y i=0) (zi : z i=0) (xt : x t=1) (yt : y t=0) (zt : z t=0)
    (xj : x j=q) (yj : y j=0) (zj : z j=0)
    (dyi : deriv y i=li) (dzi : deriv z i=p*li) (dyj : deriv y j=lj) (dzj : deriv z j=q*lj) :
    ∃ r > (0:ℝ), ∃ s : C(Time,ℝ),
      (∀ v, |s v-j|<R) ∧
      (∀ v, x (s v)+((1-deriv x j)/lj)*y (s v)=q+r*(2*(v:ℝ)-1)) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ f : C(Time,ℝ),
        (∀ v, |f v-(q-p)/(1-p)|<R ∧ f v∈Ioo 0 1) ∧
        (∀ v, (1-f v)*x (cuts h 1+h)+f v*x (cuts h 0)+
          ((1-deriv x j)/lj)*((1-f v)*y (cuts h 1+h)+f v*y (cuts h 0))=
          q+r*(2*(v:ℝ)-1)) ∧
        let P := sourceGraph y z cy.continuous cz.continuous lj ld q s
        let Q := chordGraph (y (cuts h 1+h)) (z (cuts h 1+h))
          (y (cuts h 0)) (z (cuts h 0)) lj ld q f
        (∀ v, ‖Q v‖<1) ∧ (∀ v, sideRotation (decide (li*ld<0))*(Q v-P v)∈Complex.slitPlane) ∧ Tangle.Relative P Q (elbow (P 0) 0 (P 1))
          (elbow (Q 0) (turnMark (decide (li*ld<0))) (Q 1)) {0,1} := by
  obtain ⟨r,rp,s,near,station,_inside,_left,_right,f,_limit,all⟩ := right_private_local_resolution_family
    x y z c0 dc hp hq linz jn dn Rp
    cx cy cz xi yi zi xt yt zt xj yj zj dyi dzi dyj dzj
  exact ⟨r,rp,s,near,station,all.mono (fun h data => ⟨f h,data⟩)⟩

end
end Trefoil.Nondevelopable
