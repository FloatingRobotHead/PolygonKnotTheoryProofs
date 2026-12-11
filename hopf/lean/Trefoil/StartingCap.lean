import Mathlib.Analysis.Calculus.MeanValue
import TrexagonCompat
import Trefoil.Shear

namespace Trefoil.Cap
open Set Filter Metric
open scoped Topology

private theorem constant_germ {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a)
    (zero : ∀ᶠ u in 𝓝 a, deriv f u=0) : ∀ᶠ u in 𝓝 a, f u=f a := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and zero)
  apply Filter.mem_of_superset (ball_mem_nhds a hr)
  intro u hu
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
    (fun t ht => (H ht).1.differentiableAt.differentiableWithinAt)
    (fun _ ht => (H ht).2) hu (mem_ball_self hr)

private theorem affine_projection (K : AnalyticKnot) (a : ℝ)
    (pos : 0<deriv (fun s => K.curve s 0) a)
    (flat : ∀ᶠ t in 𝓝 a, deriv (xySlope K) t=0) :
    ∃ m d : ℝ, ∀ t, K.curve t 1=m*K.curve t 0+d := by
  let x (s : ℝ) : ℝ := K.curve s 0
  let y (s : ℝ) : ℝ := K.curve s 1
  have X (t) : AnalyticAt ℝ x t := K.coordAt 0 t
  have Y (t) : AnalyticAt ℝ y t := K.coordAt 1 t
  let m := xySlope K a
  let F (t : ℝ) := y t-m*x t
  have A (t) : AnalyticAt ℝ F t := (Y t).sub (analyticAt_const.mul (X t))
  have constant := constant_germ ((Y a).deriv.div (X a).deriv pos.ne') flat
  have zero : ∀ᶠ t in 𝓝 a, deriv F t=0 := by
    filter_upwards [constant,continuousAt_const.eventually_lt (X a).deriv.continuousAt pos] with t h p
    change deriv y t/deriv x t=m at h
    have e := (div_eq_iff p.ne').mp h
    rw [show deriv F t = deriv y t-m*deriv x t from
      ((Y t).differentiableAt.hasDerivAt.sub ((X t).differentiableAt.hasDerivAt.const_mul m)).deriv,e,sub_self]
  have eq := AnalyticOnNhd.eq_of_eventuallyEq (show AnalyticOnNhd ℝ F univ from fun t _ => A t)
    (show AnalyticOnNhd ℝ (fun _ : ℝ => F a) univ from fun _ _ => analyticAt_const)
    (constant_germ (A a) zero)
  refine ⟨m,F a,fun t => ?_⟩
  exact (sub_eq_iff_eq_add.mp (congrFun eq t)).trans (add_comm _ _)

section Reframing

variable (P : AnalyticKnot → ℝ → Prop)
    (pullback : ∀ K a i j (ne : i ≠ j) r, P (reframe K i j ne r) a → P K a)
    (turn : ∀ K a, 0 < deriv (fun t => K.curve t 0) a →
      (¬ ∀ᶠ t in 𝓝 a, deriv (xySlope K) t = 0) → P K a)

include pullback turn

private theorem starts_forward (K : AnalyticKnot) (a : ℝ)
    (pos : 0<deriv K.curve a 0) : P K a := by
  have p : 0<deriv (fun s => K.curve s 0) a := by rwa [coordinate_velocity]
  by_cases l : ∀ᶠ t in 𝓝 a, deriv (xySlope K) t=0
  · let L := reframe K 1 2 (by decide) 1
    have px : 0<deriv (fun s => L.curve s 0) a := by
      rw [coordinate_velocity]; simpa [L,frame_velocity,skew_apply] using! pos
    apply pullback K a 1 2 (by decide) 1
    apply turn L a px
    intro flat
    obtain ⟨m,d,h⟩ := affine_projection K a p l
    obtain ⟨n,e,k⟩ := affine_projection L a px flat
    let base : Space := !₂[0,d,e-d]
    let dir : Space := !₂[1,m,n-m]
    have all : Icc (0:ℝ) 1 ⊆ {t ∈ Icc (0:ℝ) 1 | ∃ s : ℝ, K.curve t=base+s • dir} := by
      intro t ht
      refine ⟨ht,K.curve t 0,?_⟩
      have eq := k t
      change skew 1 2 1 (K.curve t) 1 = n*skew 1 2 1 (K.curve t) 0+e at eq
      simp [skew_apply] at eq
      ext i
      fin_cases i <;> simp [base,dir] <;> nlinarith [h t]
    exact (Icc_infinite (zero_lt_one : (0:ℝ)<1)) ((finite_line_hits K base dir 0 1).subset all)
  · exact turn K a p l

private theorem starts_transverse (K : AnalyticKnot) (a : ℝ) (j : Fin 3) (ne : (0:Fin 3)≠j)
    (v : deriv K.curve a j≠0) : P K a := by
  let r := (1-deriv K.curve a 0)/deriv K.curve a j
  apply pullback K a 0 j ne r
  apply starts_forward P pullback turn
  rw [frame_velocity,skew_apply]
  simp [r,v]

theorem of_forward_turning (K : AnalyticKnot) (a : ℝ) : P K a := by
  by_cases y : deriv K.curve a 1=0
  · by_cases z : deriv K.curve a 2=0
    · have x : deriv K.curve a 0≠0 := by
        intro h
        apply K.regular a
        ext i; fin_cases i <;> assumption
      apply pullback K a 1 0 (by decide) 1
      apply starts_transverse P pullback turn _ a 1 (by decide)
      simpa [frame_velocity,skew_apply,y] using! x
    · exact starts_transverse P pullback turn K a 2 (by decide) z
  · exact starts_transverse P pullback turn K a 1 (by decide) y

end Reframing

theorem all_starting_caps (K : AnalyticKnot) (a : ℝ) : starts K a :=
  of_forward_turning starts undo_frame initial_shortcuts K a

theorem initial_regular_time (K : AnalyticKnot) (a : ℝ) : (regularTimes K a True).Nonempty := by
  obtain ⟨b,ab,h⟩ := all_starting_caps K a
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr ab
  exact ⟨t,h t ht⟩

end Trefoil.Cap
