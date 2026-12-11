import Mathlib.Analysis.Calculus.MeanValue
import TrexagonCompat
import Trefoil.OsculatingPlane

namespace Trefoil
open Set Filter Metric
open scoped Topology

def LiesInPlane (K : AnalyticKnot) : Prop :=
  ∃ N : Space →L[ℝ] ℝ, N≠0 ∧ ∀ s, N (K.curve s)=N (K.curve 0)

theorem finite_plane_hits (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    (N : Space →L[ℝ] ℝ) (ne : N ≠ 0) (level lo hi : ℝ) :
    {t ∈ Icc lo hi | N (K.curve t) = level}.Finite := by
  let f (t : ℝ) := N (K.curve t) - level
  have analyticF : AnalyticOnNhd ℝ f univ := fun t _ =>
    ((N.analyticAt _).comp (K.analytic t trivial)).sub analyticAt_const
  by_contra infinite
  have many : {t ∈ Icc lo hi | N (K.curve t) = level}.Infinite := infinite
  obtain ⟨z, _, hz⟩ := many.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ h => h.1)
  have frequentlyZero : ∃ᶠ t in 𝓝[≠] z, f t = 0 :=
    (frequently_mem_iff_neBot.mpr hz).mono fun t ht => sub_eq_zero.mpr ht.2
  have ident := analyticF.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) frequentlyZero
  have flat (t : ℝ) : N (K.curve t) = level := sub_eq_zero.mp (ident (mem_univ t))
  exact np ⟨N, ne, fun t => (flat t).trans (flat 0).symm⟩

private theorem constant_near {f : ℝ → ℝ} {b : ℝ} (af : AnalyticAt ℝ f b)
    (flat : ∀ᶠ s in 𝓝 b, deriv f s=0) : ∀ᶠ s in 𝓝 b, f s=f b := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and flat)
  apply Filter.mem_of_superset (ball_mem_nhds b hr)
  intro u hu
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball b r).isPreconnected
    (fun t ht => (H ht).1.differentiableAt.differentiableWithinAt)
    (fun _ ht => (H ht).2) hu (mem_ball_self hr)

private theorem plane_of_flat_height (K : AnalyticKnot) (N : Space →L[ℝ] ℝ) (ne : N≠0) {b : ℝ}
    (flat : ∀ᶠ s in 𝓝 b, N (deriv K.curve s)=0) : LiesInPlane K := by
  let f (s : ℝ) := N (K.curve s)
  have A : AnalyticOnNhd ℝ f univ := fun s _ => (N.analyticAt _).comp (K.analytic s trivial)
  have D (s : ℝ) : deriv f s = N (deriv K.curve s) :=
    (N.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).differentiableAt.hasDerivAt).deriv
  have E := constant_near (A b trivial) (flat.mono (fun s h => (D s).trans h))
  have eq := A.eq_of_eventuallyEq (show AnalyticOnNhd ℝ (fun _ : ℝ => f b) univ from fun _ _ => analyticAt_const) E
  exact ⟨N,ne,fun s => (congrFun eq s).trans (congrFun eq 0).symm⟩

theorem ratio_constant {f g : ℝ → ℝ} {b : ℝ}
    (af : ∀ s, AnalyticAt ℝ f s) (ag : ∀ s, AnalyticAt ℝ g s) (ne : g b≠0)
    (W : ∀ s, deriv f s*g s - f s*deriv g s=0) :
    ∀ᶠ s in 𝓝 b, f s/g s=f b/g b := by
  apply constant_near ((af b).div (ag b) ne)
  filter_upwards [(ag b).continuousAt.eventually_ne ne] with s H
  change deriv (f/g) s=0
  rw [deriv_div (af s).differentiableAt (ag s).differentiableAt H,W,zero_div]

theorem liesInPlane_of_flat_torsion (K : AnalyticKnot) (flat : ∀ s, torsionNumerator K s=0) :
    LiesInPlane K := by
  let v (i : Fin 3) (s : ℝ) := deriv K.curve s i
  let w (i : Fin 3) (s : ℝ) := deriv (deriv K.curve) s i
  let j (i : Fin 3) (s : ℝ) := deriv (deriv (deriv K.curve)) s i
  let P (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
  have V (i s) : AnalyticAt ℝ (v i) s := ((P i).analyticAt _).comp (K.analytic s trivial).deriv
  have W (i s) : AnalyticAt ℝ (w i) s := ((P i).analyticAt _).comp (K.analytic s trivial).deriv.deriv
  have dv (i s) : HasDerivAt (v i) (w i s) s :=
    (P i).hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).deriv.differentiableAt.hasDerivAt
  have dw (i s) : HasDerivAt (w i) (j i s) s :=
    (P i).hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).deriv.deriv.differentiableAt.hasDerivAt
  let M (i k : Fin 3) (s : ℝ) := v i s*w k s - v k s*w i s
  have AM (i k s) : AnalyticAt ℝ (M i k) s := ((V i s).mul (W k s)).sub ((V k s).mul (W i s))
  have dM (i k s) : deriv (M i k) s=v i s*j k s-v k s*j i s := by
    have D := (((dv i s).mul (dw k s)).sub ((dv k s).mul (dw i s))).deriv
    change deriv (M i k) s = _ at D;rw [D];ring
  by_cases normal : ∃ b, M 0 1 b≠0
  · obtain ⟨b,hb⟩ := normal
    let A := M 2 1 b/M 0 1 b
    let B := M 0 2 b/M 0 1 b
    let N := P 2 - A • P 0 - B • P 1
    apply plane_of_flat_height K N (b := b)
    · intro e
      have h := congrArg (fun L : Space →L[ℝ] ℝ => L !₂[0,0,(1:ℝ)]) e
      change (1:ℝ)-A*0-B*0=0 at h
      linarith
    have ratios (i k : Fin 3) (alg : ∀ s, (v i s*j k s-v k s*j i s)*M 0 1 s -
        M i k s*(v 0 s*j 1 s-v 1 s*j 0 s)=0) :=
      ratio_constant (AM i k) (AM 0 1) hb (fun s => by rw [dM,dM];apply alg)
    have T (s) : (v 1 s*w 2 s-v 2 s*w 1 s)*j 0 s + (v 2 s*w 0 s-v 0 s*w 2 s)*j 1 s +
        (v 0 s*w 1 s-v 1 s*w 0 s)*j 2 s=0 := flat s
    have ra := ratios 2 1 (fun s => by dsimp [M];linear_combination -(v 1 s)*(T s))
    have rb := ratios 0 2 (fun s => by dsimp [M];linear_combination v 0 s*(T s))
    filter_upwards [ra,rb,(AM 0 1 b).continuousAt.eventually_ne hb] with s x y den
    change v 2 s-A*v 0 s-B*v 1 s=0
    change _=A at x;change _=B at y
    rw [←x,←y];field_simp [den];dsimp [M];ring
  · push_neg at normal
    by_cases moving : ∃ b, v 0 b≠0
    · obtain ⟨b,h⟩ := moving
      let A := v 1 b/v 0 b
      let N := P 1 - A • P 0
      apply plane_of_flat_height K N (b := b)
      · intro e
        have h := congrArg (fun L : Space →L[ℝ] ℝ => L !₂[0,1,(0:ℝ)]) e
        norm_num [N,P,Matrix.cons_val_succ,Matrix.cons_val_zero,Fin.reduceFinMk] at h
      have r := ratio_constant (V 1) (V 0) h (fun s => by
        rw [(dv 1 s).deriv,(dv 0 s).deriv];dsimp [M] at normal;linear_combination normal s)
      filter_upwards [r,(V 0 b).continuousAt.eventually_ne h] with s eq ne
      change v 1 s-A*v 0 s=0
      exact sub_eq_zero.mpr ((div_eq_iff ne).mp eq)
    · push_neg at moving
      apply plane_of_flat_height K (P 0) (b := 0) _ (Eventually.of_forall moving)
      intro e
      have h := congrArg (fun L : Space →L[ℝ] ℝ => L !₂[1,0,(0:ℝ)]) e
      norm_num [P] at h

theorem nonplanar_has_ordinary_point (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ s, torsionNumerator K s≠0 := by
  by_contra! all
  exact np (liesInPlane_of_flat_torsion K all)

end Trefoil
