import RoundedFlatCut
import SmoothCutClock
import KnotRemanence.LongDiagramRemanence
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section

theorem clock_mem (t : ℝ) : smoothClock t ∈ Ioo 0 1 := smoothClock_range ▸ mem_range_self t

def opened (A : FlatCutCurve) (C : ℝ) (t : ℝ) := cutInversion C (A.curve (smoothClock t))

theorem opened_tail (A : FlatCutCurve) (C : ℝ) (t : ℝ) (ht : max A.radius 5 ≤ |t|) :
    opened A C t = pullPoint t 0 0 := by
  rcases le_abs.mp ht with h|h
  · have rr : A.radius ≤ t := (le_max_left ..).trans h
    rw [opened,smoothClock_right ((le_max_right ..).trans h),← longCutClock_right A.radius_gt rr]
    exact A.long_right_tail C t rr
  · have rr : t ≤ -A.radius := by linarith [le_max_left A.radius (5:ℝ)]
    have hh : t ≤ -5 := by linarith [le_max_right A.radius (5:ℝ)]
    rw [opened,smoothClock_left hh,← longCutClock_left A.radius_gt rr]
    exact A.long_left_tail C t rr

theorem opened_regular (A : FlatCutCurve) {C : ℝ}
    (cone : ∀ s ∈ Ioo (0:ℝ) 1, (A.curve s) 2^2 ≤ C^2*cutPlaneSquare (A.curve s))
    (sm : ContDiff ℝ ∞ A.curve) (reg : ∀ s, deriv (pullProjection ∘ A.curve) s ≠ 0) :
    ContDiff ℝ ∞ (opened A C) ∧ (∀ t, deriv (pullProjection ∘ opened A C) t ≠ 0) ∧
    IsEmbedding (opened A C) := by
  let f := A.curve ∘ smoothClock
  have sf : ContDiff ℝ ∞ f := sm.comp smoothClock_smooth
  have positive (t : ℝ) : 0 < cutPlaneSquare (f t) := A.offCut _ (clock_mem t)
  have sc : ContDiff ℝ ∞ (opened A C) := by
    have eq : opened A C = fun t => (cutPlaneSquare (f t))⁻¹ • cutReflect (f t) := by
      funext t
      exact congrArg (fun h : ℝ => h⁻¹ • cutReflect (f t)) (cutDenominator_eq_plane C (cone _ (clock_mem t)))
    rw [eq]
    have sr : ContDiff ℝ ∞ (fun t => cutPlaneSquare (f t)) :=
      (((contDiff_pi.mp sf) 0).pow 2).add (((contDiff_pi.mp sf) 1).pow 2)
    apply (sr.inv (fun t => (positive t).ne')).smul
    apply contDiff_pi.mpr
    intro k; fin_cases k
    · exact ((contDiff_pi.mp sf) 0).neg
    · exact (contDiff_pi.mp sf) 1
    · exact (contDiff_pi.mp sf) 2
  refine ⟨sc,?_,?_⟩
  · intro t
    let s := smoothClock t
    let p := pullProjection (A.curve s)
    let u := deriv (pullProjection ∘ A.curve) s
    have su : ContDiff ℝ ∞ (pullProjection ∘ A.curve) :=
      ((contDiff_pi.mp sm) 0).prodMk ((contDiff_pi.mp sm) 1)
    have du := (su.differentiable (by simp) s).hasDerivAt
    have nr : cutPlaneRadiusSq p ≠ 0 := (positive t).ne'
    have dt := cutPlanarMap_hasDerivAt (g := pullProjection ∘ A.curve) (u := u)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s du)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s du) nr
    have h := dt.scomp t ((smoothClock_smooth.differentiable (by simp) t).hasDerivAt)
    have de : HasDerivAt (pullProjection ∘ opened A C)
        (deriv smoothClock t • cutPlaneTangent p u) t :=
      h.congr_of_eventuallyEq (Eventually.of_forall (fun x => cutInversion_projects C (cone _ (clock_mem x))))
    rw [de.deriv]
    apply smul_ne_zero (smoothClock_speed t).ne'
    intro zero
    let v : Plane := (-u.2,u.1)
    have hdet := cutPlaneTangent_det p u v nr
    rw [zero] at hdet
    have e : pullPlaneDet u v = 0 := by
      have hh : 0 = pullPlaneDet u v / cutPlaneRadiusSq p ^ 2 := by simpa [pullPlaneDet] using hdet
      exact (div_eq_zero_iff.mp hh.symm).resolve_right (pow_ne_zero _ nr)
    change u.1*u.1-u.2*(-u.2) = 0 at e
    exact reg s (Prod.ext (by change u.1=0; nlinarith [sq_nonneg u.2]) (by change u.2=0; nlinarith [sq_nonneg u.1]))
  · apply (IsClosedEmbedding.of_continuous_injective_isClosedMap sc.continuous ?_ ?_).isEmbedding
    · intro s t e
      exact (strictMono_of_deriv_pos smoothClock_speed).injective
        (A.injectiveOn (clock_mem s) (clock_mem t) ((cutInversion_involutive C).injective e))
    · apply standard_long_closed_map _ sc.continuous (max A.radius 5)
      · intro t h; exact opened_tail A C t (le_abs.mpr (Or.inr (by linarith)))
      · intro t h; exact opened_tail A C t (le_abs.mpr (Or.inl h))

def toOld (R : ℝ) (hR : 2<R) (t : ℝ) := (longCutParameters hR).symm ⟨smoothClock t,clock_mem t⟩

theorem clock_toOld {R : ℝ} (hR : 2<R) (t : ℝ) :
    longCutClock R (toOld R hR t) = smoothClock t := longCutParameters_clock hR _

theorem toOld_bijective {R : ℝ} (hR : 2<R) : Function.Bijective (toOld R hR) := by
  let e : ℝ ≃ Ioo (0:ℝ) 1 := Equiv.ofBijective (fun t => ⟨smoothClock t,clock_mem t⟩)
    ⟨fun _ _ h => (strictMono_of_deriv_pos smoothClock_speed).injective (congrArg Subtype.val h),
      fun y => by obtain ⟨t,h⟩ := (show y.val ∈ range smoothClock from smoothClock_range.symm ▸ y.property)
                  exact ⟨t,Subtype.ext h⟩⟩
  exact (e.trans (longCutParameters hR).symm).bijective

theorem toOld_strict {R : ℝ} (hR : 2<R) : StrictMono (toOld R hR) := by
  intro a b h
  apply (longCutClock_strictMono hR).lt_iff_lt.mp
  simpa only [clock_toOld] using strictMono_of_deriv_pos smoothClock_speed h

/-- Near each recorded visit the old clock is affine, so the change of time
has strictly positive derivative at both visits to every double point. -/
theorem toOld_positive_germ {R t : ℝ} (hR : 2<R)
    (hm : smoothClock t ∈ Ioo R⁻¹ (1-R⁻¹)) :
    ∃ v > 0, HasDerivAt (toOld R hR) v t := by
  let k := longCutSlope R
  have hk := longCutSlope_pos hR
  have eq : toOld R hR =ᶠ[𝓝 t] (fun x => (smoothClock x-1/2)/k) := by
    filter_upwards [smoothClock_smooth.continuous.continuousAt (isOpen_Ioo.mem_nhds hm)] with x hx
    have middle := longCutParameters_middle hR (⟨smoothClock x,clock_mem x⟩ : Ioo (0:ℝ) 1) hx
    change toOld R hR x ∈ Ioo (-R) R at middle
    have v := clock_toOld hR x
    rw [longCutClock_middle middle.1.le middle.2.le] at v
    apply (eq_div_iff hk.ne').mpr
    linarith [mul_comm (longCutSlope R) (toOld R hR x)]
  refine ⟨_,div_pos (smoothClock_speed t) hk,?_⟩
  exact ((((smoothClock_smooth.differentiable (by simp) t).hasDerivAt).sub_const (1/2)).div_const k).congr_of_eventuallyEq eq

end
end KnotRemanence.PolygonRounding
