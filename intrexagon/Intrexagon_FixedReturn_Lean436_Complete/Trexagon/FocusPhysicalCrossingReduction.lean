import TrexagonCompat
import FocusOriginalCutFamily
import MovingFocusRegularization
import Trefoil.CrossingModel

namespace Trefoil.MovingFocus.PhysicalCrossing
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem complex_pair_continuous : Continuous (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := by
  have identity : (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ))=
      (fun p => (p.1:ℂ)+(p.2:ℂ)*Complex.I) := by
    funext p
    apply Complex.ext <;> simp
  rw [identity]
  fun_prop

theorem equal_height_lateral_sign {y z : ℝ → ℝ} {b C D m : ℝ}
    (hb : 0<b) (hC : 0≤C) (hD : 0≤D) (hm : 0<m) (y0 : y 0=0)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b))
    (quad : ∀ᶠ s in 𝓝 (0:ℝ), |y s|≤C*s^2) :
    ∃ r>0, ∀ s∈Ioo (-r) r, ∀ Y Z δ w : ℝ, Y≠0 →
      |Z|≤D*Y^2 → 0≤δ → m≤w → z s+δ*s=Z → 0<Y*(w*Y-y s) := by
  have small := regularized_height_sign z hb (div_nonneg hC hm.le) hD jet
  obtain ⟨r,rpos,window⟩ := Metric.mem_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp small).and quad)
  refine ⟨r,rpos,?_⟩
  intro s hs Y Z δ w nY bound pos mw heights
  have near := window (show s∈Metric.ball (0:ℝ) r by
    simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using! hs)
  have gap : |y s|<m*|Y| := by
    by_cases eq : s=0
    · simp [eq,y0,mul_pos hm (abs_pos.mpr nY)]
    have hy : (C/m)*s^2 < |Y| := by
      by_contra! bad
      have bad' := near.1 (show s∈({0}:Set ℝ)ᶜ from eq) Y Z δ bad bound pos
      simp [heights] at bad'
    have lt := mul_lt_mul_of_pos_left hy hm
    have E : m*((C/m)*s^2)=C*s^2 := by field_simp
    exact near.2.trans_lt (E ▸ lt)
  rcases lt_or_gt_of_ne nY with neg|pos'
  · rw [abs_of_neg neg] at gap
    apply mul_pos_of_neg_of_neg neg
    nlinarith [neg_le_abs (y s),mul_le_mul_of_nonpos_right mw neg.le]
  · rw [abs_of_pos pos'] at gap
    exact mul_pos pos' (sub_pos.mpr ((le_abs_self (y s)).trans_lt
      (gap.trans_le (mul_le_mul_of_nonneg_right mw pos'.le))))

def elbow (a m b : ℂ) : C(Time,ℂ) :=
  ⟨fun u => max (1-2*(u:ℝ)) 0 • a +
    (1-max (1-2*(u:ℝ)) 0-max (2*(u:ℝ)-1) 0) • m +
      max (2*(u:ℝ)-1) 0 • b,by fun_prop⟩

def turnMark («over» : Bool) : ℂ := if «over» then Complex.I/2 else -Complex.I/2

theorem elbow_endpoints (a m b : ℂ) : elbow a m b 0=a ∧ elbow a m b 1=b := by
  constructor <;> norm_num [elbow]

private theorem elbow_small {a m b : ℂ} (ha : ‖a‖<1) (hm : ‖m‖<1) (hb : ‖b‖<1)
    (u : Time) : ‖elbow a m b u‖<1 := by
  have h := convex_ball (0:ℂ) 1
  by_cases lo : (u:ℝ)≤1/2
  · have w : 0≤1-2*(u:ℝ) := by linarith
    have w' : 2*(u:ℝ)-1≤0 := by linarith
    have small := h (show a∈Metric.ball 0 1 by simpa using! ha)
      (show m∈Metric.ball 0 1 by simpa using! hm) w
      (show 0≤1-(1-2*(u:ℝ)) by linarith [u.property.1]) (by ring)
    simpa [elbow,max_eq_left w,max_eq_right w',Metric.mem_ball] using! small
  · have w : 1-2*(u:ℝ)≤0 := by linarith
    have w' : 0≤2*(u:ℝ)-1 := by linarith
    have small := h (show m∈Metric.ball 0 1 by simpa using! hm)
      (show b∈Metric.ball 0 1 by simpa using! hb)
      (show 0≤1-(2*(u:ℝ)-1) by linarith [u.property.2]) w' (by ring)
    simpa [elbow,max_eq_right w,max_eq_left w',Metric.mem_ball] using! small

private theorem elbow_crossing {a b A B : ℂ} («over» : Bool)
    (left : 0<(A-a).re) (right : (B-b).re<0) (u : Time) :
    let d := elbow A (turnMark «over») B u-elbow a 0 b u
    (d.re=0 ↔ (u:ℝ)=1/2) ∧ ((u:ℝ)=1/2 → d=turnMark «over») := by
  dsimp only
  have mid : (turnMark «over»).re=0 := by cases «over» <;> norm_num [turnMark]
  have e : (elbow A (turnMark «over») B u-elbow a 0 b u).re=
      max (1-2*(u:ℝ)) 0*(A-a).re+max (2*(u:ℝ)-1) 0*(B-b).re := by
    simp [elbow,Complex.smul_re,mid,Complex.sub_re]; ring
  have atmid (m : (u:ℝ)=1/2) :
      elbow A (turnMark «over») B u-elbow a 0 b u=turnMark «over» := by
    norm_num [elbow,m]
  refine ⟨⟨fun zero => ?_,fun m => by rw [atmid m,mid]⟩,atmid⟩
  rw [e] at zero
  rcases lt_trichotomy (u:ℝ) (1/2) with lo|equal|hi
  · have pos : 0<1-2*(u:ℝ) := by linarith
    simp only [max_eq_left pos.le,max_eq_right (show 2*(u:ℝ)-1≤0 by linarith),
      zero_mul,add_zero] at zero
    exact ((mul_pos pos left).ne' zero).elim
  · exact equal
  · have pos : 0<2*(u:ℝ)-1 := by linarith
    simp only [max_eq_right (show 1-2*(u:ℝ)≤0 by linarith),max_eq_left pos.le,
      zero_mul,zero_add] at zero
    exact ((mul_neg_of_pos_of_neg pos right).ne zero).elim

private theorem relative_common_slit (p q P Q : C(Time,ℂ)) (ends : Set Time)
    (inside : ∀ z, max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖)<1)
    (eq : ∀ z∈ends, p z=P z ∧ q z=Q z) (a : ℂ)
    (slit₀ : ∀ z, a*(q z-p z)∈Complex.slitPlane)
    (slit₁ : ∀ z, a*(Q z-P z)∈Complex.slitPlane) : Tangle.Relative p q P Q ends := by
  have nz (z) := Complex.slitPlane_ne_zero (slit₀ z)
  have an : a≠0 := left_ne_zero_of_mul (nz 0)
  have ca : Continuous (fun z => a*(q z-p z)) := continuous_const.mul (q.continuous.sub p.continuous)
  have cb : Continuous (fun z => a*(Q z-P z)) := continuous_const.mul (Q.continuous.sub P.continuous)
  let L : C(Time,ℂ) := ⟨fun z => Complex.log (a*(Q z-P z))-Complex.log (a*(q z-p z)),
    (cb.clog slit₁).sub (ca.clog slit₀)⟩
  apply (Tangle.relative_iff_log p q P Q ends inside
    (fun z => sub_ne_zero.mp (right_ne_zero_of_mul (nz z))) eq).mpr
  refine ⟨L,?_,?_⟩
  · intro z
    change Complex.exp (_-_)*_=_
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (slit₁ z)),Complex.exp_log (nz z)]
    field_simp [an,right_ne_zero_of_mul (nz z)] <;> ring
  · intro z hz
    simp [L,(eq z hz).1,(eq z hz).2]

private def sideRotation («over» : Bool) : ℂ := if «over» then -Complex.I else Complex.I

private theorem slit_of_height_test {d : ℂ} {«over» : Bool}
    (sign : d.re=0 → if «over» then 0<d.im else d.im<0) :
    sideRotation «over»*d∈Complex.slitPlane := by
  by_cases h : d.re=0
  · cases «over» <;> simp_all [sideRotation,Complex.mem_slitPlane_iff,Complex.mul_re]
  · cases «over» <;> simp_all [sideRotation,Complex.mem_slitPlane_iff,Complex.mul_im]

theorem crossing_actual_ends (p q : C(Time,ℂ)) («over» : Bool)
    (inside : ∀ u, ‖p u‖<1 ∧ ‖q u‖<1)
    (left : 0<(q 0-p 0).re) (right : (q 1-p 1).re<0)
    (test : ∀ u, (q u-p u).re=0 → if «over» then 0<(q u-p u).im else (q u-p u).im<0) :
    Tangle.Relative p q (elbow (p 0) 0 (p 1))
      (elbow (q 0) (turnMark «over») (q 1)) {0,1} := by
  have sz : ‖turnMark «over»‖<1 := by cases «over» <;> norm_num [turnMark,norm_div]
  apply relative_common_slit _ _ _ _ _ _ _ (sideRotation «over»)
    (fun z => slit_of_height_test (test z))
  · intro u
    apply slit_of_height_test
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
      exact ⟨(elbow_endpoints ..).1.symm,(elbow_endpoints ..).1.symm⟩
    · obtain rfl : z=1 := h
      exact ⟨(elbow_endpoints ..).2.symm,(elbow_endpoints ..).2.symm⟩

theorem monotone_source_stations (x : ℝ → ℝ) {r : ℝ} (rp : 0<r)
    (cont : ContinuousOn x (Icc (-r) r)) (mono : StrictMonoOn x (Icc (-r) r)) :
    ∃ s : C(Time,ℝ), s 0= -r ∧ s 1=r ∧ StrictMono s ∧
      (∀ u, s u∈Icc (-r) r) ∧ (∀ u, x (s u)=(1-(u:ℝ))*x (-r)+(u:ℝ)*x r) := by
  have lr : -r<r := by linarith
  have lo := left_mem_Icc.mpr lr.le
  have hi := right_mem_Icc.mpr lr.le
  have xlr := mono lo hi lr
  let f (s : Icc (-r) r) : Icc (x (-r)) (x r) :=
    ⟨x s,mono.monotoneOn lo s.property s.property.1,
      mono.monotoneOn s.property hi s.property.2⟩
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc lr.le cont y.property
    exact ⟨⟨s,hs⟩,Subtype.ext eq⟩
  let E := Equiv.ofBijective f ⟨fun a b eq =>
    Subtype.ext (mono.injOn a.property b.property (congrArg Subtype.val eq)),sur⟩
  have ce : Continuous E := cont.restrict.subtype_mk _
  let G := ce.homeoOfEquivCompactToT2
  let b (u : Time) : Icc (x (-r)) (x r) := ⟨(1-(u:ℝ))*x (-r)+(u:ℝ)*x r,by
    constructor <;> nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr xlr.le),
      mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr xlr.le)]⟩
  have cb : Continuous b := by apply Continuous.subtype_mk; fun_prop
  let s : C(Time,ℝ) := ⟨fun u => (G.symm (b u):ℝ),
    continuous_subtype_val.comp (G.symm.continuous.comp cb)⟩
  have range (u) : s u∈Icc (-r) r := (G.symm (b u)).property
  have station (u) : x (s u)=(1-(u:ℝ))*x (-r)+(u:ℝ)*x r :=
    congrArg Subtype.val (G.apply_symm_apply (b u))
  refine ⟨s,?_,?_,?_,range,station⟩
  · apply mono.injOn (range 0) lo
    simpa using! station 0
  · apply mono.injOn (range 1) hi
    simpa using! station 1
  · intro u v uv
    by_contra bad
    have bad' : s v≤s u := le_of_not_gt bad
    have before := mono.monotoneOn (range v) (range u) bad'
    rw [station,station] at before
    have small : (u:ℝ)<(v:ℝ) := uv
    nlinarith [mul_pos (sub_pos.mpr xlr) (sub_pos.mpr small)]

def sourceGraph (y z : C(ℝ,ℝ)) (s : C(Time,ℝ)) (δ : ℝ) : C(Time,ℂ) :=
  ⟨fun u => ⟨z (s u)+δ*plateauTaper (1/4) u*s u,y (s u)⟩,
    complex_pair_continuous.comp (show Continuous
      (fun u : Time => (z (s u)+δ*plateauTaper (1/4) u*s u,y (s u))) by fun_prop)⟩

def chordGraph (x : C(ℝ,ℝ)) (s : C(Time,ℝ)) (ψ : ℝ → ℝ) (θ : ℝ) : C(Time,ℂ) :=
  ⟨fun u => ⟨x (s u)*ψ θ,x (s u)*θ⟩,
    complex_pair_continuous.comp (show Continuous
      (fun u : Time => (x (s u)*ψ θ,x (s u)*θ)) by fun_prop)⟩

@[simp] theorem sourceGraph_boundary_zero (y z : C(ℝ,ℝ)) (s : C(Time,ℝ)) (δ : ℝ) :
    sourceGraph y z s δ 0=sourceGraph y z s 0 0 := by
  have h := plateauTaper_zero (by norm_num : (0:ℝ)<1/4)
  simp only [sourceGraph,ContinuousMap.coe_mk,h,mul_zero,zero_mul,add_zero]

@[simp] theorem sourceGraph_boundary_one (y z : C(ℝ,ℝ)) (s : C(Time,ℝ)) (δ : ℝ) :
    sourceGraph y z s δ 1=sourceGraph y z s 0 1 := by
  have h := plateauTaper_one (by norm_num : (0:ℝ)<1/4)
  simp only [sourceGraph,ContinuousMap.coe_mk,h,mul_zero,zero_mul,add_zero]

set_option maxHeartbeats 1600000 in

theorem coordinate_focal_resolutions (x y z : C(ℝ,ℝ)) {ψ : ℝ → ℝ} {b upper : ℝ}
    (ax : AnalyticAt ℝ x 0) (dx : 0<deriv x 0) (xp : 0<x 0)
    (xu : x 0<upper)
    (ay : AnalyticAt ℝ y 0) (yorder : ay.order=2) (z0 : z 0=0)
    (bp : 0<b) (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b))
    (aψ : AnalyticAt ℝ ψ 0) (ψorder : aψ.order=2) :
    ∃ r>0, ∃ s : C(Time,ℝ), s 0= -r ∧ s 1=r ∧ StrictMono s ∧
      (∀ u, s u∈Icc (-r) r) ∧
      (∀ u, x (s u)=(1-(u:ℝ))*x (-r)+(u:ℝ)*x r) ∧ x (-r)<x r ∧
      (∀ u, 0<x (s u) ∧ x (s u)<upper) ∧
      (∃ u₀ : Time, s u₀=0 ∧ (u₀:ℝ)∈Ioo (1/4:ℝ) (3/4)) ∧
      ∃ δ₀>0, ∃ ε>0, ∀ θ : ℝ, |θ|<ε → θ≠0 → ∀ δ∈Icc (0:ℝ) δ₀,
        (∀ u, ‖sourceGraph y z s δ u‖<1 ∧ ‖chordGraph x s ψ θ u‖<1) ∧
        Tangle.Relative (sourceGraph y z s δ) (chordGraph x s ψ θ)
          (elbow (sourceGraph y z s 0 0) 0 (sourceGraph y z s 0 1))
          (elbow (chordGraph x s ψ θ 0) (turnMark (decide (0<θ))) (chordGraph x s ψ θ 1)) {0,1} := by
  have y0 : y 0=0 := ay.analyticOrderAt_ne_zero.mp (by change ay.order ≠ 0; rw [yorder]; norm_num)
  have ψ0 : ψ 0=0 := aψ.analyticOrderAt_ne_zero.mp (by change aψ.order ≠ 0; rw [ψorder]; norm_num)
  obtain ⟨C,Cp,quad⟩ := quadratic_outer_height_bound ay yorder
  obtain ⟨D,Dp,ψbound⟩ := quadratic_outer_height_bound aψ ψorder
  let m := x 0/2
  let M := (x 0+upper)/2
  have mp : 0<m := half_pos xp
  have Mp : 0<M := by dsimp [M]; linarith
  have Mu : M<upper := by dsimp [M]; linarith
  obtain ⟨r₀,r₀p,height_test⟩ := equal_height_lateral_sign bp Cp.le (mul_nonneg Mp.le Dp.le) mp y0 jet quad
  have xb : ∀ᶠ v in 𝓝 (0:ℝ), x v∈Ioo m M :=
    ax.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by dsimp [m]; linarith,by dsimp [M]; linarith⟩)
  have derivative : ∀ᶠ v in 𝓝 (0:ℝ), 0<deriv x v :=
    ax.deriv.continuousAt.tendsto.eventually_const_lt dx
  have sourceSize : ∀ᶠ v in 𝓝 (0:ℝ), ‖(⟨z v,y v⟩ : ℂ)‖<(1:ℝ)/4 :=
    (complex_pair_continuous.continuousAt.comp (z.continuous.continuousAt.prodMk
      y.continuous.continuousAt)).norm.tendsto.eventually_lt_const
      (by change ‖(⟨z 0,y 0⟩ : ℂ)‖<(1:ℝ)/4
          rw [y0,z0]; change ‖(0:ℂ)‖<(1:ℝ)/4; norm_num)
  have cubic : ∀ᶠ v in 𝓝 (0:ℝ), v≠0 → b/2<z v/v^3 := by
    simpa only [mem_compl_iff,mem_singleton_iff] using!
      eventually_nhdsWithin_iff.mp ((tendsto_order.mp jet).1 (b/2) (half_lt_self bp))
  have slopeLimit : Tendsto (fun v : ℝ => (x v-x 0)/v) (𝓝[≠] 0) (𝓝 (deriv x 0)) := by
    simpa only [zero_add,smul_eq_mul,inv_mul_eq_div] using! ax.differentiableAt.hasDerivAt.tendsto_slope_zero
  have linear : ∀ᶠ v in 𝓝 (0:ℝ), v≠0 →
      (deriv x 0)/2<(x v-x 0)/v ∧ (x v-x 0)/v<3*(deriv x 0)/2 := by
    have h : ∀ᶠ v in 𝓝[≠] (0:ℝ),
        (x v-x 0)/v∈Ioo ((deriv x 0)/2) (3*(deriv x 0)/2) :=
      slopeLimit.eventually (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩)
    simpa only [mem_compl_iff,mem_singleton_iff] using! eventually_nhdsWithin_iff.mp h
  obtain ⟨R₁,R₁p,linWin⟩ := Metric.mem_nhds_iff.mp linear
  obtain ⟨R,Rp,win⟩ := Metric.mem_nhds_iff.mp (xb.and (derivative.and (sourceSize.and cubic)))
  let r := min (min R R₁) r₀/2
  have rp : 0<r := half_pos (lt_min (lt_min Rp R₁p) r₀p)
  have rhalf : r<min (min R R₁) r₀ := half_lt_self (lt_min (lt_min Rp R₁p) r₀p)
  have rR : r<R := rhalf.trans_le ((min_le_left ..).trans (min_le_left ..))
  have rR₁ : r<R₁ := rhalf.trans_le ((min_le_left ..).trans (min_le_right ..))
  have rr₀ : r<r₀ := rhalf.trans_le (min_le_right ..)
  have window (v : ℝ) (hv : v∈Icc (-r) r) :
      x v∈Ioo m M ∧ 0<deriv x v ∧ ‖(⟨z v,y v⟩ : ℂ)‖<(1:ℝ)/4 ∧
        (v≠0 → b/2<z v/v^3) := by
    apply win
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ⟨hv.1,hv.2⟩).trans_lt rR
  have mono : StrictMonoOn x (Icc (-r) r) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) x.continuous.continuousOn
      (fun v hv => (window v (by rw [interior_Icc] at hv; exact Ioo_subset_Icc_self hv)).2.1)
  obtain ⟨s,s0,s1,sm,srange,station⟩ := monotone_source_stations x rp x.continuous.continuousOn mono
  have lr : -r≤r := by linarith
  have focusCore : ∃ u₀ : Time, s u₀=0 ∧ (u₀:ℝ)∈Ioo (1/4:ℝ) (3/4) := by
    obtain ⟨u₀,atFocus⟩ := (intermediate_value_univ (0:Time) 1 s.continuous
      (show (0:ℝ)∈Icc (s 0) (s 1) by rw [s0,s1]; constructor <;> linarith))
    have leftSlopes := linWin (show -r∈Metric.ball (0:ℝ) R₁ by
      simpa [Metric.mem_ball,Real.dist_eq,abs_neg,abs_of_pos rp] using! rR₁) (neg_ne_zero.mpr rp.ne')
    have rightSlopes := linWin (show r∈Metric.ball (0:ℝ) R₁ by
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos rp] using! rR₁) rp.ne'
    have L₀ : (deriv x 0)*r/2 < x 0-x (-r) := by
      have h := (lt_div_iff_of_neg (show -r<0 from neg_neg_of_pos rp)).mp leftSlopes.1
      nlinarith
    have L₁ : x 0-x (-r)<3*(deriv x 0)*r/2 := by
      have h := (div_lt_iff_of_neg (by linarith : -r<0)).mp leftSlopes.2
      nlinarith
    have R₀ : (deriv x 0)*r/2 < x r-x 0 := by
      have h := (lt_div_iff₀ rp).mp rightSlopes.1
      nlinarith
    have R₁ : x r-x 0<3*(deriv x 0)*r/2 := by
      have h := (div_lt_iff₀ rp).mp rightSlopes.2
      nlinarith
    have middle := station u₀
    rw [atFocus] at middle
    have gap := mono (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) (by linarith : -r<r)
    refine ⟨u₀,atFocus,?_,?_⟩ <;> nlinarith
  have leftSign : z (-r)<0 := by
    have positive : 0<z (-r)/(-r)^3 :=
      (half_pos bp).trans ((window (-r) (left_mem_Icc.mpr lr)).2.2.2 (neg_ne_zero.mpr rp.ne'))
    have neg : (-r)^3<0 := by rw [show (-r)^3= -(r^3) by ring]; exact neg_neg_of_pos (pow_pos rp 3)
    exact ((div_pos_iff.mp positive).resolve_left (fun h => (not_lt_of_gt neg) h.2)).1
  have rightSign : 0<z r := by
    have positive : 0<z r/r^3 :=
      (half_pos bp).trans ((window r (right_mem_Icc.mpr lr)).2.2.2 rp.ne')
    exact (div_pos_iff_of_pos_right (pow_pos rp 3)).mp positive
  let δ₀ := 1/(4*(r+1))
  have δp : 0<δ₀ := by dsimp [δ₀]; positivity
  have δsmall : δ₀*r<(1:ℝ)/4 := by
    dsimp [δ₀]
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ (by positivity : 0<4*(r+1))]
    linarith
  have qsmall : ∀ᶠ θ in 𝓝 (0:ℝ), M*‖(⟨ψ θ,θ⟩ : ℂ)‖<(1:ℝ)/4 :=
    (continuousAt_const.mul
      (complex_pair_continuous.continuousAt.comp
        (aψ.continuousAt.prodMk continuousAt_id)).norm).tendsto.eventually_lt_const
        (by change M*‖(⟨ψ 0,0⟩ : ℂ)‖<(1:ℝ)/4
            rw [ψ0]; change M*‖(0:ℂ)‖<(1:ℝ)/4; norm_num)
  have margin : 0<min (-z (-r)) (z r)/2 := half_pos (lt_min (neg_pos.mpr leftSign) rightSign)
  have qheight : ∀ᶠ θ in 𝓝 (0:ℝ), M*|ψ θ|<min (-z (-r)) (z r)/2 :=
    (continuousAt_const.mul aψ.continuousAt.abs).tendsto.eventually_lt_const (by simpa [ψ0] using! margin)
  obtain ⟨ε,εp,outer⟩ := Metric.mem_nhds_iff.mp (ψbound.and (qsmall.and qheight))
  refine ⟨r,rp,s,s0,s1,sm,srange,station,mono (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr)
    (by linarith),fun u => ⟨mp.trans (window (s u) (srange u)).1.1,
      (window (s u) (srange u)).1.2.trans Mu⟩,focusCore,δ₀,δp,ε,εp,?_⟩
  intro θ near nonzero δ hδ
  have ob := outer (show θ∈Metric.ball (0:ℝ) ε by simpa [Metric.mem_ball,Real.dist_eq] using! near)
  have taper (u : Time) : 0≤plateauTaper (1/4) u ∧ plateauTaper (1/4) u≤1 :=
    ⟨plateauTaper_nonneg (by norm_num) u,plateauTaper_le_one _ _⟩
  have pSize (u : Time) : ‖sourceGraph y z s δ u‖<1 := by
    have vs := window (s u) (srange u)
    have val : sourceGraph y z s δ u=
        (⟨z (s u),y (s u)⟩ : ℂ)+(δ*plateauTaper (1/4) u*s u : ℝ) := by
      apply Complex.ext <;> simp [sourceGraph]
    have su : |s u|≤r := abs_le.mpr (srange u)
    have correction : |δ*plateauTaper (1/4) u*s u|≤δ₀*r := by
      rw [abs_mul,abs_mul,abs_of_nonneg hδ.1,abs_of_nonneg (taper u).1]
      exact mul_le_mul
        ((mul_le_of_le_one_right hδ.1 (taper u).2).trans hδ.2) su (abs_nonneg _) δp.le
    rw [val]
    have estimate := norm_add_le (⟨z (s u),y (s u)⟩ : ℂ)
      ((δ*plateauTaper (1/4) u*s u : ℝ) : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at estimate
    linarith [vs.2.2.1]
  have qSize (u : Time) : ‖chordGraph x s ψ θ u‖<1 := by
    have vs := window (s u) (srange u)
    have val : chordGraph x s ψ θ u=x (s u) • (⟨ψ θ,θ⟩ : ℂ) := by
      apply Complex.ext <;> simp [chordGraph,Complex.smul_re,Complex.smul_im]
    rw [val,norm_smul,Real.norm_eq_abs,abs_of_pos (mp.trans vs.1.1)]
    have estimate := mul_le_mul_of_nonneg_right vs.1.2.le (norm_nonneg (⟨ψ θ,θ⟩ : ℂ))
    linarith [ob.2.1]
  have heightBound (u : Time) : |x (s u)*ψ θ|≤(M*D)*θ^2 := by
    rw [abs_mul,abs_of_pos (mp.trans (window (s u) (srange u)).1.1)]
    calc x (s u)*|ψ θ| ≤ M*(D*θ^2) :=
          mul_le_mul (window (s u) (srange u)).1.2.le ob.1 (abs_nonneg _) Mp.le
      _ = (M*D)*θ^2 := by ring
  have smallHeight (u : Time) : |x (s u)*ψ θ|<min (-z (-r)) (z r)/2 := by
    rw [abs_mul,abs_of_pos (mp.trans (window (s u) (srange u)).1.1)]
    exact (mul_le_mul_of_nonneg_right (window (s u) (srange u)).1.2.le (abs_nonneg _)).trans_lt ob.2.2
  have left : 0<(chordGraph x s ψ θ 0-sourceGraph y z s δ 0).re := by
    rw [sourceGraph_boundary_zero]
    change 0<x (s 0)*ψ θ-(z (s 0)+0*plateauTaper (1/4) 0*s 0)
    simp only [s0,zero_mul,add_zero]
    have h := smallHeight 0
    rw [s0] at h
    linarith [min_le_left (-z (-r)) (z r),neg_le_abs (x (-r)*ψ θ)]
  have right : (chordGraph x s ψ θ 1-sourceGraph y z s δ 1).re<0 := by
    rw [sourceGraph_boundary_one]
    change x (s 1)*ψ θ-(z (s 1)+0*plateauTaper (1/4) 1*s 1)<0
    simp only [s1,zero_mul,add_zero]
    have h := smallHeight 1
    rw [s1] at h
    linarith [min_le_right (-z (-r)) (z r),le_abs_self (x r*ψ θ)]
  refine ⟨fun u => ⟨pSize u,qSize u⟩,?_⟩
  have relative := crossing_actual_ends (sourceGraph y z s δ) (chordGraph x s ψ θ)
    (decide (0<θ)) (fun u => ⟨pSize u,qSize u⟩) left right ?_
  · simpa only [sourceGraph_boundary_zero,sourceGraph_boundary_one] using! relative
  · intro u equal
    have heights : z (s u)+(δ*plateauTaper (1/4) u)*s u=x (s u)*ψ θ := by
      change x (s u)*ψ θ-(z (s u)+δ*plateauTaper (1/4) u*s u)=0 at equal
      linarith
    have hs : s u∈Ioo (-r₀) r₀ := by
      constructor <;> linarith [(srange u).1,(srange u).2]
    have sign := height_test (s u) hs θ (x (s u)*ψ θ) (δ*plateauTaper (1/4) u)
      (x (s u)) nonzero (heightBound u) (mul_nonneg hδ.1 (taper u).1)
      (window (s u) (srange u)).1.1.le heights
    change if decide (0<θ)=true then 0<x (s u)*θ-y (s u) else x (s u)*θ-y (s u)<0
    by_cases pos : 0<θ
    · simpa [pos] using! pos_of_mul_pos_right sign pos.le
    · simpa [pos] using! neg_of_mul_pos_right sign (le_of_not_gt pos)

end
end Trefoil.MovingFocus.PhysicalCrossing
