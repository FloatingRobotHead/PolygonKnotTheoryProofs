import TrexagonCompat
import AlignedSpectatorClearance

namespace Trefoil.AlignedCut
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem remote_axis_clearance {f : ℝ → E} {d : E}
    (inj : InjOn f (Icc (0:ℝ) 1)) (height : E →ₗ[ℝ] ℝ)
    (hd : 0 < height d) (support : ∀ u ∈ Icc (0:ℝ) 1, height (f u) ≤ height d)
    (order : Aligned f d) {cut p i j : ℝ}
    (hc : cut ∈ Icc (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (hit : f cut = p • d)
    (hi : i < cut) (hj : cut < j) :
    Disjoint (axisPart d 0 p) (f '' Icc j 1) ∧
      Disjoint (radial (f '' Icc 0 i)) (axisPart d p 1) := by
  have hp' := Ioo_subset_Icc_self hp
  have dn : d ≠ 0 := by rintro rfl; simp at hd
  constructor
  · apply disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ ⟨u,hu,eq⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hc.1.trans (hj.le.trans hu.1), hu.2⟩
    rcases lt_or_eq_of_le hq.2 with less|same
    · have uc := order u hu' cut hc q ⟨hq.1,hq.2.trans hp.2.le⟩ p hp' eq hit less
      exact (not_lt_of_ge (hj.le.trans hu.1)) uc
    · subst q
      have uc := inj hu' hc (eq.trans hit.symm)
      linarith [hu.1]
  · apply disjoint_left.mpr
    rintro _ ⟨⟨k,_⟩,⟨hk,⟨u,hu,rfl⟩⟩,rfl⟩ ⟨q,hq,eq⟩
    change q • d = k • f u at eq
    change k ∈ Icc (0:ℝ) 1 at hk
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans (hi.le.trans hc.2)⟩
    have qp := hp.1.trans_le hq.1
    have kp : 0 < k := by
      rcases lt_or_eq_of_le hk.1 with lt|eqk
      · exact lt
      · subst k; rw [zero_smul] at eq; exact (smul_ne_zero qp.ne' dn eq).elim
    have tip : f u = (k⁻¹*q) • d := by
      rw [mul_smul, eq, inv_smul_smul₀ kp.ne']
    have sup := support u hu'
    rw [tip, map_smul, smul_eq_mul] at sup
    have upper : k⁻¹*q ≤ 1 := by nlinarith
    have lower : q ≤ k⁻¹*q := by
      simpa only [one_mul] using!
        mul_le_mul_of_nonneg_right ((one_le_inv₀ kp).2 hk.2) qp.le
    rcases lt_or_eq_of_le (hq.1.trans lower) with lt|same
    · have cu := order cut hc u hu' p hp' _ ⟨qp.le.trans lower,upper⟩ hit tip lt
      exact (not_lt_of_ge (hu.2.trans hi.le)) cu
    · have uc := inj hu' hc ((tip.trans (congrArg (fun z : ℝ => z • d) same.symm)).trans hit.symm)
      linarith [hu.2]

theorem stable_remote_axis_clearance {f : ℝ → E} {d : E}
    (cont : Continuous f) (inj : InjOn f (Icc (0:ℝ) 1))
    (height : E →ₗ[ℝ] ℝ) (hd : 0 < height d)
    (support : ∀ u ∈ Icc (0:ℝ) 1, height (f u) ≤ height d)
    (order : Aligned f d) {cut p i j : ℝ}
    (hc : cut ∈ Icc (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (hit : f cut = p • d)
    (hi : i < cut) (hj : cut < j) :
    ∃ ε > 0, ∀ o : E, ‖o‖ ≤ ε →
      Disjoint (cthickening ε (axisPart d 0 p)) (cthickening ε (f '' Icc j 1)) ∧
      Disjoint (sweep o (balls ε (f '' Icc 0 i))) (cthickening ε (axisPart d p 1)) := by
  obtain ⟨away,cone⟩ := remote_axis_clearance inj height hd support order hc hp hit hi hj
  obtain ⟨α,ap,near⟩ := away.exists_cthickenings (axisPart_compact ..) (isCompact_Icc.image cont).isClosed
  obtain ⟨β,bp,far⟩ := cone.exists_cthickenings (radial_compact (isCompact_Icc.image cont))
    (axisPart_compact ..).isClosed
  refine ⟨min α β,lt_min ap bp,?_⟩
  intro o small
  exact ⟨near.mono (cthickening_mono (min_le_left ..) _) (cthickening_mono (min_le_left ..) _),
    far.mono ((sweep_perturbed small (Subset.rfl : balls (min α β) (f '' Icc 0 i) ⊆ _)).trans
      (cthickening_mono (min_le_right ..) _)) (cthickening_mono (min_le_right ..) _)⟩

theorem moving_remote_arc_clearance {f : ℝ → E} {d : E}
    (cont : Continuous f) (origin : f 0 = 0) (inj : InjOn f (Icc (0:ℝ) 1))
    (height : E →ₗ[ℝ] ℝ) (hd : 0 < height d)
    (support : ∀ u ∈ Icc (0:ℝ) 1, height (f u) ≤ height d)
    (order : Aligned f d) {cut p i j : ℝ}
    (hc : cut ∈ Icc (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (hit : f cut = p • d)
    (i0 : 0 ≤ i) (hi : i < cut) (hj : cut < j) :
    ∃ ε > 0, ∃ η > 0, ∀ n : ℝ, |n| < η →
      Disjoint (cthickening ε (axisPart d 0 p)) (f '' Icc j 1) ∧
      Disjoint (sweep (f n) (f '' Icc n i)) (cthickening ε (axisPart d p 1)) := by
  obtain ⟨ε,ep,stable⟩ := stable_remote_axis_clearance cont inj height hd support order hc hp hit hi hj
  obtain ⟨η,et,near⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=0)) ε ep
  refine ⟨ε,ep,η,et,?_⟩
  intro n hn
  have close {x : ℝ} (hx : |x| < η) : dist (f x) (f 0) ≤ ε :=
    (near (by simpa only [Real.dist_eq,sub_zero] using! hx)).le
  obtain ⟨one,two⟩ := stable (f n) (by simpa only [origin,dist_zero_right] using! close hn)
  refine ⟨one.mono_right (self_subset_cthickening _),two.mono_left ?_⟩
  rintro _ ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨r,hr,f x,?_,rfl⟩
  by_cases x0 : 0 ≤ x
  · exact ⟨f x,⟨x,⟨x0,hx.2⟩,rfl⟩,by simpa using! ep.le⟩
  · have ax : |x| ≤ |n| := by
      rw [abs_of_neg (lt_of_not_ge x0),abs_of_neg (lt_of_le_of_lt hx.1 (lt_of_not_ge x0))]
      exact neg_le_neg hx.1
    exact ⟨f 0,⟨0,⟨le_rfl,i0⟩,rfl⟩,close (ax.trans_lt hn)⟩

end Trefoil.AlignedCut
