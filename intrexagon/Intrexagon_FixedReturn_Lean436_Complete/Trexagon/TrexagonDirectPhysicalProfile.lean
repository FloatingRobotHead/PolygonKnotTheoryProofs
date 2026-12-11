import TrexagonCompat
import Trefoil.StationaryCubeAtLoss
import TrexagonDirectProfileNarrowing

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter Metric GraphMetric DirectNarrowing
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ}
variable (D : SourceBumps K a t n) (j : Fin n) (b : Fin n → ℝ)
variable (Q : ContDiffBump (D.site j))

theorem exists_subordinate_profile {U : Set ℝ} (near : U ∈ 𝓝 (D.site j)) :
    ∃ Q : ContDiffBump (D.site j), tsupport (Q : ℝ → ℝ) ⊆ U ∧
      ∀ x, Q x ≠ 0 → D.bump j x = 1 := by
  obtain ⟨s,hs,inside⟩ : ∃ s > 0, closedBall (D.site j) s ⊆ U ∩ ball (D.site j) (D.bump j).rIn :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem near (ball_mem_nhds _ (D.bump j).rIn_pos))
  let q : ContDiffBump (D.site j) := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  have support : tsupport (q : ℝ → ℝ) = closedBall (D.site j) s := q.tsupport_eq
  refine ⟨q,fun x hx => (inside (support ▸ hx)).1,?_⟩
  intro x hx
  have hsup := subset_tsupport (q : ℝ → ℝ) (show x ∈ Function.support (q : ℝ → ℝ) from hx)
  exact (D.bump j).one_of_mem_closedBall (ball_subset_closedBall (inside (support ▸ hsup)).2)

noncomputable def narrowArc (p : ℝ × ℝ) (which : Bool) (s : ℝ) : Space :=
  if which then edge (K.curve a) (K.curve t) s else
    maskedArc D.bent b j Q p (a+s*(t-a))

private theorem narrowArc_smooth (which : Bool) : ContDiff ℝ 2
    (fun z : (ℝ × ℝ) × ℝ => D.narrowArc j b Q z.1 which z.2) := by
  let y (z : (ℝ × ℝ) × ℝ) := a+z.2*(t-a)
  have cy : ContDiff ℝ 2 y := by dsimp [y]; fun_prop
  cases which
  · change ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ =>
      K.curve (y z) + ∑ k, ((Function.update b j (z.1.1 + z.1.2*Q (y z))) k *
        D.bump k (y z)) • (D.chart k).normal)
    apply ContDiff.add ((K.analytic.contDiff (n:=2)).comp cy)
    apply ContDiff.sum
    intro k _
    have c : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ =>
        (Function.update b j (z.1.1 + z.1.2*Q (y z))) k) := by
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self]
        exact (contDiff_fst.comp contDiff_fst).add
          ((contDiff_snd.comp contDiff_fst).mul (Q.contDiff.comp cy))
      · simp only [Function.update_of_ne hk]
        exact contDiff_const
    exact (c.mul ((D.bump k).contDiff.comp cy)).smul contDiff_const
  · simp only [narrowArc,if_true,edge]
    fun_prop

noncomputable def narrowFamily : TwoArcFamily (ℝ × ℝ) where
  arc := D.narrowArc j b Q
  slope := fun p which s => fderiv ℝ (fun z : (ℝ × ℝ) × ℝ =>
    D.narrowArc j b Q z.1 which z.2) (p,s) (0,1)
  values := fun which => (D.narrowArc_smooth j b Q which).continuous
  slopes := fun which => ((D.narrowArc_smooth j b Q which).continuous_fderiv (by norm_num)).clm_apply continuous_const
  derivative := by
    intro p which s
    exact ((D.narrowArc_smooth j b Q which).contDiffAt.hasStrictFDerivAt_fderiv (x:=(p,s))
      (by norm_num)).comp_hasStrictDerivAt s ((hasStrictDerivAt_const s p).prodMk (hasStrictDerivAt_id s))
  joined := by
    rintro p s (rfl|rfl)
    · simp [narrowArc,maskedArc,edge,D.bent_at_anchor]
    · simpa [narrowArc,maskedArc,edge] using! D.endpoints_fixed.self_of_nhds
        (Function.update b j (p.1+p.2*Q t))

theorem narrow_arc_original (d : ℝ) (which : Bool) :
    (D.narrowFamily j b Q).arc (d,0) which =
      D.family.arc (t,Function.update b j d) which := by
  funext s
  cases which <;> simp [narrowFamily,narrowArc,maskedArc,family,rawArc,
    D.bent_at_anchor,D.endpoints_fixed.self_of_nhds]

theorem narrow_trace_original (d : ℝ) :
    (D.narrowFamily j b Q).trace (d,0) = D.family.trace (t,Function.update b j d) := by
  unfold TwoArcFamily.trace
  exact iUnion_congr (fun w => by rw [D.narrow_arc_original j b Q d w])

theorem narrow_regular_base
    (old : D.family.regularEdges (t,Function.update b j 0)) :
    (D.narrowFamily j b Q).regularEdges (0,0) := by
  let F := D.narrowFamily j b Q
  have arcs (w : Bool) : F.arc (0,0) w = D.family.arc (t,Function.update b j 0) w :=
    D.narrow_arc_original j b Q 0 w
  have slopes (w : Bool) (s : ℝ) :
      F.slope (0,0) w s = D.family.slope (t,Function.update b j 0) w s := by
    have d1 := (F.derivative (0,0) w s).hasDerivAt
    rw [arcs w] at d1
    exact d1.unique (D.family.derivative (t,Function.update b j 0) w s).hasDerivAt
  refine ⟨fun w s => ?_,fun w => ?_,fun s hs => ?_⟩
  · exact (slopes w s) ▸ old.1 w s
  · change Function.Injective (fun s : Time => F.arc (0,0) w s)
    rw [arcs]
    exact old.2.1 w
  · change LinearIndependent ℝ ![F.slope (0,0) false s,F.slope (0,0) true s]
    rw [slopes,slopes]
    exact old.2.2 s hs

private theorem narrow_onlyJoins {d θ : ℝ} (at' : a < t) (dn : d ≠ 0)
    (spectators : ∀ k, k ≠ j → b k ≠ 0)
    (regular : (D.narrowFamily j b Q).regularEdges (weights d θ)) :
    (D.narrowFamily j b Q).onlyJoins (weights d θ) := by
  let F := D.narrowFamily j b Q
  let p := weights d θ
  have noMeet := masked_no_interior D.bent (edge (K.curve a) (K.curve t)) D.site j b Q
    (Q.one_of_mem_closedBall (mem_closedBall_self Q.rIn_pos.le)) spectators
    (fun coeff u hu v hv hit => by
      obtain ⟨k,hk,hs,_⟩ := (D.central_meetings coeff hu hv).mp hit
      exact ⟨k,hk,hs⟩) dn θ
  intro s v eq
  by_cases hs : s = 0 ∨ s = 1
  · exact ⟨regular.2.1 true ((F.joined p s hs).symm.trans eq),hs⟩
  by_cases hv : v = 0 ∨ v = 1
  · have same := regular.2.1 false (eq.trans (F.joined p v hv).symm)
    exact ⟨same,same ▸ hv⟩
  have interiorParam (u : Time) (hu : ¬(u=0 ∨ u=1)) : (u:ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne u.property.1 (fun h => hu (.inl (Subtype.ext h.symm))),
     lt_of_le_of_ne u.property.2 (fun h => hu (.inr (Subtype.ext h)))⟩
  have si := interiorParam s hs
  exact (noMeet _ (show a+(s:ℝ)*(t-a) ∈ Ioo a t by
      constructor <;> nlinarith [mul_pos si.1 (sub_pos.mpr at'),
        mul_pos (sub_pos.mpr si.2) (sub_pos.mpr at')])
    v (interiorParam v hv) eq).elim

theorem eventually_narrow_isotopic (at' : a < t)
    (spectators : ∀ k, k ≠ j → b k ≠ 0)
    (old : D.family.regularEdges (t,Function.update b j 0)) :
    ∀ᶠ d in 𝓝 (0:ℝ), d ≠ 0 →
      AmbientIsotopic (D.family.trace (t,Function.update b j d))
        ((D.narrowFamily j b Q).trace (0,d)) := by
  let F := D.narrowFamily j b Q
  obtain ⟨R,hR,regular⟩ := weights_in_neighborhood (F.regularEdges_near (D.narrow_regular_base j b Q old))
  filter_upwards [ball_mem_nhds (0:ℝ) hR] with d small
  intro dn
  have dR : |d| < R := by simpa [Metric.mem_ball,Real.dist_eq] using! small
  have cv : Continuous (weights d) := by unfold weights; fun_prop
  have motion (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      ∀ᶠ v in 𝓝 u, AmbientIsotopic (F.trace (weights d u)) (F.trace (weights d v)) :=
    cv.continuousAt.eventually (F.local_motion (regular d dR u hu)
      (D.narrow_onlyJoins j b Q at' dn spectators (regular d dR u hu)))
  have iso := family_motion_on_connected (fun z => F.trace (weights d z)) isPreconnected_Icc motion
    (left_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)) (right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1))
  simpa [weights,F,D.narrow_trace_original] using! iso

theorem physical_narrowing_motion {l r ρ : ℝ} (at' : a < t) (lr : l ≤ r) (ρpos : 0 < ρ)
    (spectators : ∀ k, k ≠ j → b k ≠ 0)
    (old : D.family.regularEdges (t,Function.update b j 0))
    (plateau : ∀ x, Q x ≠ 0 → D.bump j x = 1)
    (H h : ℝ → ℝ) (gain : ℝ) (hd : ∀ u ∈ Icc l r, HasDerivAt H (h u) u)
    (hc : ContinuousOn h (Icc l r)) (hp : ∀ u ∈ Icc l r, 0 < h u) :
    ∃ e ∈ Ioo (0:ℝ) ρ, ∀ d : ℝ, |d| = e →
      AmbientIsotopic (D.family.trace (t,Function.update b j d))
        ((D.narrowFamily j b Q).trace (0,d)) ∧
      (∀ x, (d * Q x) * D.bump j x = d * Q x) ∧
      (∀ u ∈ Icc l r, 0 < deriv (fun x => H x + d*Q x*gain) u) ∧
      StrictMonoOn (fun x => H x+d*Q x*gain) (Icc l r) := by
  obtain ⟨R,hR,iso⟩ := Metric.mem_nhds_iff.mp (D.eventually_narrow_isotopic j b Q at' spectators old)
  have smooth : ContDiff ℝ 1 (Q : ℝ → ℝ) := Q.contDiff
  have dq (x : ℝ) := (smooth.differentiable (by norm_num) x).hasDerivAt
  obtain ⟨δ,hδ,heights⟩ := uniform_narrow_height lr gain hd (fun u _ => dq u)
    hc (smooth.continuous_deriv (by norm_num)).continuousOn hp
  let e := min ρ (min R δ) / 2
  have low : 0 < e := half_pos (lt_min ρpos (lt_min hR hδ))
  have upper : e < min ρ (min R δ) := half_lt_self (lt_min ρpos (lt_min hR hδ))
  refine ⟨e,⟨low,upper.trans_le (min_le_left ..)⟩,?_⟩
  intro d mag
  have dR : |d| < R := mag ▸ upper.trans_le ((min_le_right ..).trans (min_le_left ..))
  have dδ : |d| < δ := mag ▸ upper.trans_le ((min_le_right ..).trans (min_le_right ..))
  have dn : d ≠ 0 := fun hz => by simp [hz] at mag; linarith
  have str : ∀ x, (d * Q x) * D.bump j x = d * Q x := by
    intro x
    by_cases z : Q x = 0
    · simp [z]
    · rw [plateau _ z,mul_one]
  exact ⟨iso (by simpa [Metric.mem_ball, Real.dist_eq] using! dR) dn,str,heights d dδ⟩

end
end Trefoil.OneHole.Extraction.SourceBumps
