import TrexagonCompat
import Trefoil.Statement
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Field.Periodic

namespace Trefoil
open Set Filter
open scoped Topology RealInnerProductSpace

theorem finite_line_hits (K : AnalyticKnot) (base d : Space) (lo hi : ℝ) :
    {t ∈ Icc lo hi | ∃ s : ℝ, K.curve t = base + s • d}.Finite := by
  classical
  let u (t : ℝ) := (innerSL ℝ d (K.curve t - base)) * (‖d‖^2)⁻¹
  let g (t : ℝ) := K.curve t - base - u t • d
  have analyticU (t : ℝ) : AnalyticAt ℝ u t :=
    (((innerSL ℝ d).analyticAt _).comp ((K.analytic t trivial).sub analyticAt_const)).mul analyticAt_const
  have analyticG : AnalyticOnNhd ℝ g univ := fun t _ =>
    ((K.analytic t trivial).sub analyticAt_const).sub ((analyticU t).fun_smul analyticAt_const)
  have hit (t : ℝ) (hs : ∃ s : ℝ, K.curve t = base + s • d) : g t = 0 := by
    obtain ⟨s,hs⟩ := hs
    by_cases h : d = 0
    · simp [g,u,h,hs]
    · have hn : ‖d‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
      simp only [g, u, hs, add_sub_cancel_left, innerSL_apply_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mul_assoc, mul_inv_cancel₀ hn, mul_one, sub_self]
  by_contra infiniteHits
  obtain ⟨z, _, hz⟩ := (show {t ∈ Icc lo hi | ∃ s : ℝ, K.curve t = base + s • d}.Infinite
    from infiniteHits).exists_accPt_of_subset_isCompact isCompact_Icc (fun _ h => h.1)
  have freq : ∃ᶠ t in 𝓝[≠] z, g t = 0 :=
    (frequently_mem_iff_neBot.mpr hz).mono fun t ht => hit t ht.2
  have ident := analyticG.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) freq
  have hper : Function.Periodic u 1 := fun x => by simp [u, K.periodic x]
  have cont : Continuous u := continuous_iff_continuousAt.mpr fun t => (analyticU t).continuousAt
  obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) cont.continuousOn
  have best : IsLocalMax u m := Filter.Eventually.of_forall fun x => by
    obtain ⟨y,hy,eq⟩ := hper.exists_mem_Ico₀ zero_lt_one x
    rw [eq]; exact hmax (Ico_subset_Icc_self hy)
  have repr : K.curve = fun t => u t • d + base := by
    funext t
    have H : K.curve t - base - u t • d = 0 := ident (mem_univ t)
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp H)
  have tangent := (((analyticU m).differentiableAt.hasDerivAt.smul_const d).add_const base).deriv
  apply K.regular m
  rw [repr, tangent, best.deriv_eq_zero, zero_smul]

theorem finite_contact_times (K : AnalyticKnot) (a : ℝ) (D : Finset Space)
    (cover : ∀ t ∈ Ioo a (a+1), contact K a t →
      ∃ d ∈ D, ∃ s : ℝ, K.curve t = K.curve a + s • d) :
    {t ∈ Ioo a (a+1) | contact K a t}.Finite := by
  classical
  have hf := D.finite_toSet.biUnion (fun d _ => finite_line_hits K (K.curve a) d a (a+1))
  apply hf.subset
  rintro t ⟨ht, h⟩
  obtain ⟨d, hd, s, hs⟩ := cover t ht h
  exact mem_iUnion₂.mpr ⟨d,hd,⟨Ioo_subset_Icc_self ht, s, hs⟩⟩

end Trefoil
