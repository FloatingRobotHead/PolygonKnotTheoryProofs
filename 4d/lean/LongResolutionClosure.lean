import AnnularChart
import CrossingInput
namespace KnotRemanence.Oriented.Annular
open Set Filter Topology Real
open scoped ContDiff
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A smooth regular long diagram with any independently marked crossings.
All its finitely many resolutions share straight tails. -/
structure LongCube (m : ℕ) where
  count : ℕ
  p : ℝ → ProjectionPlane
  smooth : ContDiff ℝ ∞ p
  regular : ∀ t, deriv p t ≠ 0
  visit : Fin count × Bool → ℝ
  distinct : Function.Injective visit
  paired : ∀ j, p (visit (j,false)) = p (visit (j,true))
  transverse : ∀ j, pullPlaneDet (deriv p (visit (j,false))) (deriv p (visit (j,true))) ≠ 0
  complete : ∀ s t, s ≠ t → p s = p t → ∃ j e, s=visit (j,e) ∧ t=visit (j,!e)
  mark : Fin m ↪ Fin count
  height : Cube m → ℝ → ℝ
  hsmooth : ∀ b, ContDiff ℝ ∞ (height b)
  switched : ∀ b i, if b i then height b (visit (mark i,true)) < height b (visit (mark i,false))
    else height b (visit (mark i,false)) < height b (visit (mark i,true))
  bg : Fin count → Bool
  fixed : ∀ b j, j ∉ range mark → if bg j then height b (visit (j,true)) < height b (visit (j,false))
    else height b (visit (j,false)) < height b (visit (j,true))
  tails : ∃ r : ℝ, ∀ u, r ≤ |u| → p u = (u,0) ∧ ∀ b, height b u=0

namespace LongCube
variable {m : ℕ} (C : LongCube m)

/-- A cut size big enough for the whole family, including horizontal excursions
of the compact portion of the shadow. The construction below accepts any such size. -/
structure Fits (R : ℝ) : Prop where
  positive : 0<R
  tails : ∀ u, R ≤ |u| → C.p u=(u,0) ∧ ∀ b, C.height b u=0
  interior : ∀ u, |u| ≤ R → |(C.p u).1| ≤ R
  visits : ∀ j, |C.visit j| ≤ R

theorem exists_fits : ∃ R, C.Fits R := by
  obtain ⟨r,tail⟩ := C.tails
  have bounded : BddAbove ((fun u => |(C.p u).1|) '' Icc (-r) r) :=
    (isCompact_Icc.image (C.smooth.continuous.fst.abs)).bddAbove
  obtain ⟨a,ha⟩ := bounded
  obtain ⟨b,hb⟩ := (finite_range (fun j => |C.visit j|)).bddAbove
  let R := max (max 1 r) (max a b)
  have hr : r ≤ R := (le_max_right 1 r).trans (le_max_left _ _)
  have h1 : 1 ≤ R := (le_max_left 1 r).trans (le_max_left _ _)
  refine ⟨R,lt_of_lt_of_le zero_lt_one h1,fun u h => tail u (hr.trans h),?_,?_⟩
  · intro u hu
    by_cases outer : r ≤ |u|
    · rw [(tail u outer).1]; exact hu
    · exact (ha ⟨u,abs_le.mp (le_of_not_ge outer),rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun j => (hb ⟨j,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

def time (R s : ℝ) := (4*R)*(s-1/2)
def tick (R u : ℝ) := u/(4*R)+1/2
def strip (R : ℝ) (p : ProjectionPlane) : ProjectionPlane := (tick R p.1,p.2)
def planar (R : ℝ) (s : ℝ) := chart (strip R (C.p (time R s)))
def high (R : ℝ) (b : Cube m) (s : ℝ) := C.height b (time R s)

private theorem time_tick {R : ℝ} (h : 0<R) (s : ℝ) : time R (tick R s)=s := by
  unfold time tick; field_simp; ring
private theorem tick_time {R : ℝ} (h : 0<R) (s : ℝ) : tick R (time R s)=s := by
  unfold time tick; field_simp; ring

private theorem outer_time {R s : ℝ} (h : 0<R) (hu : s ≤ 1/4 ∨ 3/4 ≤ s) : R ≤ |time R s| := by
  unfold time
  rcases hu with hl|hr
  · exact (le_neg_of_le_neg (by nlinarith [mul_nonneg h.le (sub_nonneg.mpr hl)] :
      (4*R)*(s-1/2) ≤ -R)).trans (neg_le_abs _)
  · exact (by nlinarith [mul_nonneg h.le (sub_nonneg.mpr hr)] : R ≤ (4*R)*(s-1/2)).trans (le_abs_self _)

theorem planar_outside {R : ℝ} (h : C.Fits R) (s : ℝ) (hs : s ≤ 1/4 ∨ 3/4 ≤ s) :
    C.planar R s = chart (s,0) := by
  simp [planar,(h.tails _ (outer_time h.positive hs)).1,strip,tick_time h.positive]

theorem high_outside {R : ℝ} (h : C.Fits R) (b : Cube m) (s : ℝ) (hs : s ≤ 1/4 ∨ 3/4 ≤ s) :
    C.high R b s = 0 := (h.tails _ (outer_time h.positive hs)).2 b

private theorem strip_range {R s : ℝ} (h : C.Fits R) (hs : s ∈ Ico (0:ℝ) 1) :
    (strip R (C.p (time R s))).1 ∈ Ico (0:ℝ) 1 := by
  by_cases outside : R ≤ |time R s|
  · simpa [strip,(h.tails _ outside).1,tick_time h.positive] using hs
  · have hb := abs_le.mp (h.interior _ (le_of_not_ge outside))
    change 0 ≤ _/(4*R)+1/2 ∧ _/(4*R)+1/2 < 1
    have hr := h.positive
    constructor <;> field_simp <;> linarith [hb.1,hb.2]

theorem planar_smooth (R : ℝ) : ContDiff ℝ ∞ (C.planar R) := by
  have ht : ContDiff ℝ ∞ (time R) := by unfold time; fun_prop
  have hp := C.smooth.comp ht
  apply chart_smooth.comp
  exact ((hp.fst.div_const _).add contDiff_const).prodMk hp.snd

private def speed (R : ℝ) (v : ProjectionPlane) : ProjectionPlane := (v.1,(4*R)*v.2)

private theorem planar_deriv {R : ℝ} (h : C.Fits R) (s : ℝ) :
    HasDerivAt (C.planar R) (tangent (strip R (C.p (time R s))) (speed R (deriv C.p (time R s)))) s := by
  have ht : HasDerivAt (time R) (4*R) s := by
    unfold time
    simpa only [id_eq,mul_one] using (((hasDerivAt_id s).sub_const (1/2:ℝ)).const_mul (4*R))
  have hp := ((C.smooth.differentiable (by simp) (time R s)).hasDerivAt).scomp s ht
  have hx : HasDerivAt (fun t => (C.p (time R t)).1) (((4*R) • deriv C.p (time R s)).1) s := hp.fst
  have hy : HasDerivAt (fun t => (C.p (time R t)).2) (((4*R) • deriv C.p (time R s)).2) s := hp.snd
  have hpair := ((hx.div_const (4*R)).add_const (1/2:ℝ)).prodMk hy
  apply chart_deriv
  apply hpair.congr_deriv
  have hr := h.positive.ne'
  ext <;> simp [speed,smul_eq_mul]; field_simp

private theorem wrapped_deriv {R s : ℝ} (h : C.Fits R) (hs : s ∈ Ico (0:ℝ) 1) :
    deriv (wrap (C.planar R)) s =
      tangent (strip R (C.p (time R s))) (speed R (deriv C.p (time R s))) := by
  have eq := wrap_local _ _ chart_axis_periodic (C.planar_outside h) s
  rw [Int.floor_eq_zero_iff.mpr hs] at eq
  simp only [Int.cast_zero,sub_zero] at eq
  exact eq.deriv_eq.trans (C.planar_deriv h s).deriv

def shadow (R : ℝ) (h : C.Fits R) : OneHole.PeriodicShadow C.count where
  curve := wrap (C.planar R)
  smooth := wrap_smooth (C.planar_smooth R) chart_axis_periodic (C.planar_outside h)
  periodic := wrap_periodic _
  visit j := tick R (C.visit j)
  inPeriod j := by
    have hb := abs_le.mp (h.visits j)
    have hr := h.positive
    unfold tick
    constructor <;> field_simp <;> linarith [hb.1,hb.2]
  distinct := by
    intro i j e
    exact C.distinct (by simpa only [time_tick h.positive] using congrArg (time R) e)
  pair j := by
    have mem (e : Bool) : tick R (C.visit (j,e)) ∈ Ico (0:ℝ) 1 := by
      have hb := abs_le.mp (h.visits (j,e)); have hr := h.positive
      unfold tick; constructor <;> field_simp <;> linarith [hb.1,hb.2]
    simp only [wrap,Int.fract_eq_self.mpr (mem _),planar,time_tick h.positive,C.paired j]
  regular s := by
    have eq := wrap_local _ _ chart_axis_periodic (C.planar_outside h) s
    have hd := (C.planar_deriv h (s-(⌊s⌋:ℝ))).scomp s ((hasDerivAt_id s).sub_const (⌊s⌋:ℝ))
    have reg := C.regular (time R (s-(⌊s⌋:ℝ)))
    apply ne_of_eq_of_ne (eq.deriv_eq.trans (by simpa only [Function.comp_def,id_eq,one_smul] using hd.deriv))
    apply tangent_ne
    intro z
    have x := congrArg Prod.fst z
    have y := congrArg Prod.snd z
    change _ = (0:ℝ) at x
    change (4*R)*_ = (0:ℝ) at y
    exact reg (Prod.ext x ((mul_eq_zero.mp y).resolve_left (by have := h.positive; positivity)))
  transverse j := by
    have mem (e : Bool) : tick R (C.visit (j,e)) ∈ Ico (0:ℝ) 1 := by
      have hb := abs_le.mp (h.visits (j,e)); have hr := h.positive
      unfold tick; constructor <;> field_simp <;> linarith [hb.1,hb.2]
    rw [C.wrapped_deriv h (mem false),C.wrapped_deriv h (mem true)]
    simp only [time_tick h.positive,C.paired j]
    rw [chart_det]
    apply mul_ne_zero (by positivity)
    have hs (u v : ProjectionPlane) : pullPlaneDet (speed R u) (speed R v) = 4*R*pullPlaneDet u v := by
      simp [pullPlaneDet,speed]; ring
    rw [hs]; exact mul_ne_zero (by have := h.positive; positivity) (C.transverse j)
  complete s hs t ht ne eq := by
    simp only [wrap,Int.fract_eq_self.mpr hs,Int.fract_eq_self.mpr ht,planar] at eq
    have same := chart_injective (C.strip_range h hs) (C.strip_range h ht) eq
    have hx := congrArg (fun p : ProjectionPlane => time R p.1) same
    simp only [strip,time_tick h.positive] at hx
    have time_ne : time R s ≠ time R t := fun e => ne (by simpa only [tick_time h.positive] using congrArg (tick R) e)
    have hy := congrArg Prod.snd same
    obtain ⟨j,e,ha,hb⟩ := C.complete _ _ time_ne (Prod.ext hx hy)
    exact ⟨j,e,by simpa only [tick_time h.positive] using congrArg (tick R) ha,
      by simpa only [tick_time h.positive] using congrArg (tick R) hb⟩

/-- Close a spatial long curve by winding its straight ends together once.
This is an explicit map of the oriented parameter circle, shared by all faces. -/
def closeCurve (R : ℝ) (f : ℝ → PullSpace) : Curve :=
  closedSource 1 0 (wrap (fun s =>
    let u := f (time R s)
    let w := chart (strip R (pullProjection u))
    pullPoint w.1 w.2 (u 2)))

def spatial (b : Cube m) (u : ℝ) := pullPoint (C.p u).1 (C.p u).2 (C.height b u)

private theorem visit_range {R : ℝ} (h : C.Fits R) (j) : tick R (C.visit j) ∈ Ico (0:ℝ) 1 :=
  (C.shadow R h).inPeriod j

def closedCube (R : ℝ) (h : C.Fits R) : ClosedCrossingCube m where
  count := C.count
  shadow := (C.shadow R h).curve
  periodic := (C.shadow R h).periodic
  smooth := (C.shadow R h).smooth
  regular := (C.shadow R h).regular
  visit := (C.shadow R h).visit
  inPeriod := (C.shadow R h).inPeriod
  distinctVisits := (C.shadow R h).distinct
  paired := (C.shadow R h).pair
  transverse := (C.shadow R h).transverse
  complete := (C.shadow R h).complete
  mark := C.mark
  height b := wrap (C.high R b)
  heightPeriodic _ := wrap_periodic _
  heightSmooth b := wrap_smooth (q := C.high R b) (base := fun _ => (0:ℝ)) ((C.hsmooth b).comp (show ContDiff ℝ ∞ (time R) by unfold time; fun_prop))
    (fun _ => rfl : Function.Periodic (fun _ : ℝ => (0:ℝ)) 1) (C.high_outside h b)
  switched b i := by
    change (if b i then wrap _ (tick R _) < wrap _ (tick R _) else wrap _ (tick R _) < wrap _ (tick R _))
    simpa only [wrap,Int.fract_eq_self.mpr (C.visit_range h _), high,time_tick h.positive] using
      (show (if b i then C.height b (C.visit (C.mark i,true)) < C.height b (C.visit (C.mark i,false))
       else C.height b (C.visit (C.mark i,false)) < C.height b (C.visit (C.mark i,true))) from C.switched b i)
  fixedOver := C.bg
  fixed b j hj := by
    change (if C.bg j then wrap _ (tick R _) < wrap _ (tick R _) else wrap _ (tick R _) < wrap _ (tick R _))
    simpa only [wrap,Int.fract_eq_self.mpr (C.visit_range h _),high,time_tick h.positive] using C.fixed b j hj

theorem close_corner (R : ℝ) (h : C.Fits R) (b : Cube m) :
    closeCurve R (C.spatial b) = resolved (C.closedCube R h) b := rfl

theorem close_embedding {R : ℝ} (h : C.Fits R) (b : Cube m) :
    IsEmbedding (closeCurve R (C.spatial b)) := resolved_embedding (C.closedCube R h) b

/-- Crossing direction and writhe sign are preserved in the closed diagram.
The planar determinant changes by a strictly positive factor. -/
theorem closed_determinant {R : ℝ} (h : C.Fits R) (j : Fin C.count) :
    ∃ a : ℝ, 0<a ∧
      pullPlaneDet (deriv (C.closedCube R h).shadow ((C.closedCube R h).visit (j,false)))
        (deriv (C.closedCube R h).shadow ((C.closedCube R h).visit (j,true))) =
      a * pullPlaneDet (deriv C.p (C.visit (j,false))) (deriv C.p (C.visit (j,true))) := by
  change ∃ a : ℝ, 0<a ∧ pullPlaneDet (deriv (wrap (C.planar R)) (tick R (C.visit (j,false)))) (deriv (wrap (C.planar R)) (tick R (C.visit (j,true)))) = _
  rw [C.wrapped_deriv h (C.visit_range h (j,false)),C.wrapped_deriv h (C.visit_range h (j,true))]
  simp only [time_tick h.positive,C.paired j]
  rw [chart_det]
  refine ⟨(2*π*(exp (strip R (C.p (C.visit (j,true)))).2)^2)*(4*R),by have := h.positive; positivity,?_⟩
  simp only [speed,pullPlaneDet]
  ring

end LongCube

/-- Keep one marked crossing fixed on a genuine closed cube. -/
def fixFirst {m : ℕ} (C : ClosedCrossingCube (m+1)) (bit : Bool) : ClosedCrossingCube m where
  count := C.count
  shadow := C.shadow
  periodic := C.periodic
  smooth := C.smooth
  regular := C.regular
  visit := C.visit
  inPeriod := C.inPeriod
  distinctVisits := C.distinctVisits
  paired := C.paired
  transverse := C.transverse
  complete := C.complete
  mark := (Fin.succEmb m).trans C.mark
  height b := C.height (cubeCons bit b)
  heightPeriodic b := C.heightPeriodic _
  heightSmooth b := C.heightSmooth _
  switched b i := C.switched (cubeCons bit b) i.succ
  fixedOver := Function.update C.fixedOver (C.mark 0) bit
  fixed b j outside := by
    by_cases hj : j=C.mark 0
    · subst j
      cases bit with
      | false => simpa [cubeCons] using C.switched (cubeCons false b) 0
      | true => simpa [cubeCons] using C.switched (cubeCons true b) 0
    · rw [Function.update_of_ne hj]
      apply C.fixed
      rintro ⟨k,rfl⟩
      cases k using Fin.cases with
      | zero => exact hj rfl
      | succ i => exact outside ⟨i,rfl⟩

theorem closed_cutoff {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G)
    (hv : HasOrder (system d) v) (k : ℕ) (C : ClosedCrossingCube ((d+1)+k)) :
    altSum ((d+1)+k) (fun b => v (resolved C b)) = 0 := by
  induction k with
  | zero => exact hv C
  | succ k ih =>
    exact sub_eq_zero.mpr ((ih (fixFirst C false)).trans (ih (fixFirst C true)).symm)

/-- The closed finite-type hypothesis alone kills every higher difference
of a smooth long resolution family with any common admissible annular closure. -/
theorem long_cutoff {G : Type*} [AddCommGroup G] {d : ℕ} (v : Curve → G)
    (hv : HasOrder (system d) v) (k : ℕ) (C : LongCube ((d+1)+k)) {R : ℝ} (h : C.Fits R) :
    altSum ((d+1)+k) (fun b => v (LongCube.closeCurve R (C.spatial b))) = 0 :=
  closed_cutoff v hv k (C.closedCube R h)

#print axioms LongCube.closed_determinant
#print axioms LongCube.close_embedding
#print axioms long_cutoff

end
end KnotRemanence.Oriented.Annular
