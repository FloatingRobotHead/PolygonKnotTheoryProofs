import TrexagonCompat
import MovingFocusRelativeHeights

namespace Trefoil.MovingFocus.Examples
open Set Filter
open scoped Topology

theorem canonical_cubic_return_parameters :
    ∃ r > (0:ℝ), ∀ s : ℝ, 0 < |s| → |s| < r →
      ∀ U δ : ℝ, |U| ≤ s^4 → 0 ≤ δ →
        ∃ h : C(Time,Time), StrictMono h ∧ h 0=0 ∧ h 1=1 ∧
          (∀ u : Time, (h u : ℝ) =
            (returnedHeight (fun v => v^3+δ*v) s U (1/2) (2*(u:ℝ)) -
              returnedHeight (fun v => v^3+δ*v) s U (1/2) 0) /
            (returnedHeight (fun v => v^3+δ*v) s U (1/2) 2 -
              returnedHeight (fun v => v^3+δ*v) s U (1/2) 0)) ∧
          (∀ x ∈ Icc (0:ℝ) 2, 0 < returnedHeight (fun v => v^3+δ*v) s U (1/2) x) := by
  have analytic : AnalyticAt ℝ (fun s : ℝ => s^3) 0 := analyticAt_id.pow 3
  have order : analytic.order=3 := by
    apply (analytic.order_eq_nat_iff (n:=3)).mpr
    exact ⟨fun _ => 1,analyticAt_const,one_ne_zero,
      Filter.Eventually.of_forall (fun s => by simp)⟩
  obtain ⟨e,r,unit,rp,good⟩ := cubic_returned_arcs_uniform analytic order
    (C:=1) (c:=1/2) (by norm_num) (by norm_num) (by norm_num)
  have epos : e=1 := by
    rcases unit with positive|negative
    · exact positive
    have hp : 0 < r/2 := half_pos rp
    have sign := (good (r/2) (by simpa [abs_of_pos hp] using! hp)
      (by rw [abs_of_pos hp]; exact half_lt_self rp) 0 0
      (by simpa using! (pow_nonneg hp.le 4)) le_rfl).2.2
      1 ⟨by norm_num,by norm_num⟩
    simp only [returnedHeight_cut,negative,zero_mul,add_zero,neg_one_mul] at sign
    nlinarith [sq_nonneg ((r/2)^2)]
  subst e
  refine ⟨r,rp,?_⟩
  intro s sn small U δ bound nonnegative
  obtain ⟨cont,mono,positive⟩ := good s sn small U δ (by simpa using! bound) nonnegative
  simp only [one_mul] at cont mono positive
  obtain ⟨h,mh,hzero,hone,formula,_⟩ := normalize_returned_height cont mono
  exact ⟨h,mh,hzero,hone,formula,positive⟩

end Trefoil.MovingFocus.Examples
