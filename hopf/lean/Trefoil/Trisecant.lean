import TrexagonCompat
import Trefoil.Statement
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue

namespace Trefoil
open Set Filter
open scoped Topology

private theorem transverse_wronskian
    {L A B r s X Y Z X' Y' Z' u v : ℝ}
    (hL : L ≠ 0) (hL₁ : L ≠ 1) (hY : Y ≠ 0)
    (ax : X'*A = (1-L)+r*X)
    (ay : u*A = r*Y) (az : v*A = r*Z)
    (by' : u*B = s*Y+L*Y') (bz : v*B = s*Z+L*Z') :
    Y*Z' - Z*Y' = 0 := by
  have hA : A ≠ 0 := by
    rintro rfl
    have hr : r=0 := (mul_eq_zero.mp (by simpa using! ay.symm)).resolve_right hY
    rw [hr] at ax; apply hL₁; linarith
  have product : (A*L)*(Y*Z'-Z*Y') = 0 := by
    linear_combination B*Y*az - B*Z*ay - A*Y*bz + A*Z*by'
  exact (mul_eq_zero.mp product).resolve_left (mul_ne_zero hA hL)

theorem trisecant_patch_planar (f : Fin 3 → ℝ → ℝ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    {a : ℝ} {I J : Set ℝ} (hI : IsOpen I) (ha : a ∈ I)
    (hJ : IsOpen J) (conn : IsPreconnected J) (hne : J.Nonempty)
    (base : ∀ i, f i a = 0) (dx : deriv (f 0) a = 1)
    (dy : deriv (f 1) a = 0) (dz : deriv (f 2) a = 0)
    (offset : ∀ t ∈ J, f 1 t ≠ 0) (k l : ℝ → ℝ → ℝ)
    (da : ∀ t ∈ J, DifferentiableAt ℝ (k · t) a ∧ DifferentiableAt ℝ (l · t) a)
    (db : ∀ t ∈ J, DifferentiableAt ℝ (k a) t ∧ DifferentiableAt ℝ (l a) t)
    (distinct : ∀ t ∈ J, l a t ≠ 0 ∧ l a t ≠ 1)
    (inc : ∀ b ∈ I, ∀ t ∈ J, ∀ i, f i (k b t) = (1-l b t)*f i b + l b t*f i t) :
    ∃ m : ℝ, ∀ t, f 2 t = m*f 1 t := by
  have hd i x := (analytic i x trivial).differentiableAt.hasDerivAt
  have wronskian (t : ℝ) (ht : t ∈ J) :
      f 1 t * deriv (f 2) t - f 2 t * deriv (f 1) t = 0 := by
    have first (i : Fin 3) : deriv (f i) (k a t) * deriv (k · t) a =
        (1-l a t)*deriv (f i) a + deriv (l · t) a*f i t := by
      have hl := (da t ht).2.hasDerivAt
      have lhs := (hd i (k a t)).comp a (da t ht).1.hasDerivAt
      have rhs := (((hl.const_sub 1).mul (hd i a)).add (hl.mul_const (f i t)))
      have eq := lhs.unique (rhs.congr_of_eventuallyEq (by
        filter_upwards [hI.mem_nhds ha] with b hb using inc b hb t ht i))
      simpa [base] using! eq
    have second (i : Fin 3) : deriv (f i) (k a t) * deriv (k a) t =
        deriv (l a) t*f i t + l a t*deriv (f i) t := by
      have lhs := (hd i (k a t)).comp t (db t ht).1.hasDerivAt
      have rhs := (db t ht).2.hasDerivAt.mul (hd i t)
      have eq := lhs.unique (rhs.congr_of_eventuallyEq (by
        filter_upwards [hJ.mem_nhds ht] with z hz
        simpa [base] using! inc a ha z hz i))
      simpa using! eq
    exact transverse_wronskian (distinct t ht).1 (distinct t ht).2 (offset t ht)
      (by simpa [dx] using! first 0)
      (by simpa [dy] using! first 1)
      (by simpa [dz] using! first 2) (second 1) (second 2)
  let ratio := fun t => f 2 t / f 1 t
  have diff (t) (ht : t ∈ J) := (hd 2 t).div (hd 1 t) (offset t ht)
  obtain ⟨m, hm⟩ := hJ.exists_is_const_of_deriv_eq_zero conn
    (show DifferentiableOn ℝ ratio J from fun t ht => (diff t ht).differentiableAt.differentiableWithinAt)
    (by
      intro t ht
      change deriv (f 2 / f 1) t = 0
      rw [(diff t ht).deriv]
      have H := wronskian t ht
      simp only [mul_comm (deriv (f 2) t) (f 1 t), H, zero_div])
  obtain ⟨t,ht⟩ := hne
  have right : AnalyticOnNhd ℝ (fun z => m*f 1 z) univ :=
    fun z _ => analyticAt_const.mul (analytic 1 z trivial)
  have agree : f 2 =ᶠ[𝓝 t] (fun z => m*f 1 z) := by
    filter_upwards [hJ.mem_nhds ht] with z hz
    exact (div_eq_iff (offset z hz)).mp (hm z hz)
  exact ⟨m, fun z => (analytic 2).eqOn_of_preconnected_of_eventuallyEq right
    isPreconnected_univ (mem_univ t) agree (mem_univ z)⟩

theorem trisecant_rectangle_forces_plane (f : Fin 3 → ℝ → ℝ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    {a : ℝ} {I J : Set ℝ} (hI : IsOpen I) (ha : a ∈ I)
    (hJ : IsOpen J) (hne : J.Nonempty)
    (base : ∀ i, f i a = 0) (dx : deriv (f 0) a = 1)
    (dy : deriv (f 1) a = 0) (dz : deriv (f 2) a = 0)
    (k l : ℝ → ℝ → ℝ)
    (da : ∀ t ∈ J, DifferentiableAt ℝ (k · t) a ∧ DifferentiableAt ℝ (l · t) a)
    (db : ∀ t ∈ J, DifferentiableAt ℝ (k a) t ∧ DifferentiableAt ℝ (l a) t)
    (distinct : ∀ t ∈ J, l a t ≠ 0 ∧ l a t ≠ 1)
    (inc : ∀ b ∈ I, ∀ t ∈ J, ∀ i, f i (k b t) = (1-l b t)*f i b + l b t*f i t) :
    ∃ n₁ n₂ : ℝ, (n₁ ≠ 0 ∨ n₂ ≠ 0) ∧ ∀ t, n₁*f 1 t + n₂*f 2 t = 0 := by
  classical
  by_cases existsOffset : ∃ t ∈ J, f 1 t ≠ 0
  · obtain ⟨t, ht, off⟩ := existsOffset
    have near : J ∩ {z | f 1 z ≠ 0} ∈ 𝓝 t := Filter.inter_mem (hJ.mem_nhds ht)
      ((analytic 1 t trivial).continuousAt.eventually_ne off)
    obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp near
    let W := Metric.ball t r
    have nonempty : W.Nonempty := ⟨t, Metric.mem_ball_self hr⟩
    have inside : ∀ z ∈ W, z ∈ J := fun z hz => (ball hz).1
    obtain ⟨m, hm⟩ := trisecant_patch_planar f analytic hI ha Metric.isOpen_ball
      (convex_ball t r).isPreconnected nonempty base dx dy dz (fun z hz => (ball hz).2)
      k l (fun z hz => da z (inside z hz)) (fun z hz => db z (inside z hz))
      (fun z hz => distinct z (inside z hz)) (fun b hb z hz => inc b hb z (inside z hz))
    exact ⟨-m,1,Or.inr one_ne_zero,fun z => by rw [hm]; ring⟩
  · obtain ⟨t,ht⟩ := hne
    have locally : f 1 =ᶠ[𝓝 t] 0 := by
      filter_upwards [hJ.mem_nhds ht] with z hz
      by_contra h
      exact existsOffset ⟨z,hz,h⟩
    have all := (analytic 1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ t) locally
    exact ⟨1,0,Or.inl one_ne_zero,fun z => by simpa using! all (mem_univ z)⟩

end Trefoil
