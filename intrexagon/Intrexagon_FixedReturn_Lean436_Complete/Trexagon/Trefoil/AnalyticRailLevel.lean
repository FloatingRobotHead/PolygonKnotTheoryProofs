import TrexagonCompat
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology

private theorem different_values_across_hit {f : ℝ → ℝ} (hf : Continuous f) {r c x y : ℝ}
    (order : (f 0 < r ∧ r < f 1) ∨ (f 1 < r ∧ r < f 0))
    (only : ∀ z ∈ Icc (0 : ℝ) 1, f z = r → z = c)
    (hx : x ∈ Ico (0 : ℝ) c) (hy : y ∈ Ioc c (1 : ℝ)) : f x ≠ f y := by
  intro same
  have left : r ∉ f '' Icc 0 x := by
    rintro ⟨z, hz, eq⟩
    exact (not_le_of_gt hx.2) ((only z ⟨hz.1, (hz.2.trans hx.2.le).trans (hy.1.le.trans hy.2)⟩ eq) ▸ hz.2)
  have right : r ∉ f '' Icc y 1 := by
    rintro ⟨z, hz, eq⟩
    have zc := only z ⟨((hx.1.trans hx.2.le).trans hy.1.le).trans hz.1, hz.2⟩ eq
    exact (hy.1.trans_le hz.1).ne zc.symm
  rcases order with increasing | decreasing
  · rcases le_total r (f x) with h | h
    · exact left (intermediate_value_Icc hx.1 hf.continuousOn ⟨increasing.1.le, h⟩)
    · exact right (intermediate_value_Icc hy.2 hf.continuousOn ⟨same ▸ h, increasing.2.le⟩)
  · rcases le_total r (f x) with h | h
    · exact right (intermediate_value_Icc' hy.2 hf.continuousOn ⟨decreasing.1.le, same ▸ h⟩)
    · exact left (intermediate_value_Icc' hx.1 hf.continuousOn ⟨h, decreasing.2.le⟩)

theorem unique_levels_of_regular_right_germ {f : ℝ → ℝ} (hf : Continuous f) {r c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (root : f c = r) (regular : ∀ᶠ z in 𝓝[>] c, deriv f z ≠ 0)
    (order : (f 0 < r ∧ r < f 1) ∨ (f 1 < r ∧ r < f 0))
    (only : ∀ z ∈ Icc (0 : ℝ) 1, f z = r → z = c) :
    ∀ᶠ y in 𝓝[>] c, y ∈ Ioo (0 : ℝ) 1 ∧ deriv f y ≠ 0 ∧
      ∀ z ∈ Icc (0 : ℝ) 1, f z = f y ↔ z = y := by
  obtain ⟨d, dp, reg⟩ := Metric.mem_nhdsWithin_iff.mp regular
  let b := c + min d (1-c) / 2
  have cb : c < b := by dsimp [b]; linarith [lt_min dp (sub_pos.mpr hc.2)]
  have bd : b < c+d := by dsimp [b]; linarith [min_le_left d (1-c)]
  have b1 : b < 1 := by dsimp [b]; linarith [min_le_right d (1-c),hc.2]
  have noCrit {z : ℝ} (hz : z ∈ Ioo c b) : deriv f z ≠ 0 := by
    apply reg
    refine ⟨?_, hz.1⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1,hz.2]
  have inj : InjOn f (Ioo c b) := by
    have unequal {x y : ℝ} (hx : x ∈ Ioo c b) (hy : y ∈ Ioo c b) (h : x < y) : f x ≠ f y := by
      intro same
      obtain ⟨z, hzx, dz⟩ := exists_deriv_eq_zero h hf.continuousOn same
      exact noCrit ⟨hx.1.trans hzx.1, hzx.2.trans hy.2⟩ dz
    intro x hx y hy same
    exact le_antisymm (le_of_not_gt (fun h => unequal hy hx h same.symm))
      (le_of_not_gt (fun h => unequal hx hy h same))
  have away : f c ∉ f '' Icc b 1 := by
    rintro ⟨z, hz, eq⟩
    have zc := only z ⟨(hc.1.trans cb).le.trans hz.1, hz.2⟩ (eq.trans root)
    exact (cb.trans_le hz.1).ne zc.symm
  have avoid : ∀ᶠ y in 𝓝 c, f y ∉ f '' Icc b 1 :=
    hf.continuousAt.eventually ((isCompact_Icc.image hf).isClosed.isOpen_compl.mem_nhds away)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds cb).filter_mono nhdsWithin_le_nhds,
    avoid.filter_mono nhdsWithin_le_nhds] with y cy yb far
  have yI : y ∈ Ioo c b := ⟨cy, yb⟩
  have y1 := yb.trans b1
  refine ⟨⟨hc.1.trans cy, y1⟩, noCrit yI, ?_⟩
  intro z hz
  refine ⟨fun same => ?_, fun eq => congrArg f eq⟩
  rcases lt_trichotomy z c with zc | zc | cz
  · exact (different_values_across_hit hf order only ⟨hz.1, zc⟩ ⟨cy, y1.le⟩ same).elim
  · subst z
    exact (cy.ne (only y ⟨(hc.1.trans cy).le, y1.le⟩ (same.symm.trans root)).symm).elim
  · by_cases zb : z < b
    · exact inj ⟨cz, zb⟩ yI same
    · exact (far ⟨z, ⟨le_of_not_gt zb, hz.2⟩, same⟩).elim

theorem regular_unique_levels_on_right {f : ℝ → ℝ} (hf : Continuous f) {r c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (root : f c = r) (analytic : AnalyticAt ℝ f c)
    (order : (f 0 < r ∧ r < f 1) ∨ (f 1 < r ∧ r < f 0))
    (only : ∀ z ∈ Icc (0 : ℝ) 1, f z = r → z = c) :
    ∀ᶠ y in 𝓝[>] c, y ∈ Ioo (0 : ℝ) 1 ∧ deriv f y ≠ 0 ∧
      ∀ z ∈ Icc (0 : ℝ) 1, f z = f y ↔ z = y := by
  have isolated := analytic.deriv.eventually_eq_zero_or_eventually_ne_zero
  have nonflat : ¬ (∀ᶠ z in 𝓝 c, deriv f z = 0) := by
    intro flat
    obtain ⟨d, dp, near⟩ := Metric.mem_nhds_iff.mp (analytic.eventually_analyticAt.and flat)
    have constant : ∀ᶠ z in 𝓝 c, f z = f c := by
      filter_upwards [ball_mem_nhds c dp] with z hz
      exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c d).isPreconnected
        (fun x hx => (near hx).1.differentiableAt.differentiableWithinAt)
        (fun x hx => (near hx).2) hz (mem_ball_self dp)
    have window : ∀ᶠ z in 𝓝 c, z ∈ Ioo (0:ℝ) 1 := isOpen_Ioo.mem_nhds hc
    have greater : ∀ᶠ z in 𝓝[>] c, c < z := self_mem_nhdsWithin
    obtain ⟨z, hz, zc, eq⟩ := ((window.filter_mono nhdsWithin_le_nhds).and
        (greater.and (constant.filter_mono nhdsWithin_le_nhds))).exists
    exact (lt_irrefl c) ((only z (Ioo_subset_Icc_self hz) (eq.trans root)) ▸ zc)
  have regular : ∀ᶠ z in 𝓝[>] c, deriv f z ≠ 0 :=
    (isolated.resolve_left nonflat).filter_mono (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  exact unique_levels_of_regular_right_germ hf hc root regular order only

end Trefoil.Tangle
