import TrexagonCompat
import Trefoil.AngularObservation
import Mathlib.Analysis.Complex.Basic

namespace Trefoil.Planar
open Set Filter
open scoped Topology ComplexConjugate

theorem remove_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (A : AnalyticOnNhd ℝ f univ) (nonzero : ∃ s, f s≠0) (b : ℝ) :
    ∃ n : ℕ, ∃ g : ℝ → E, AnalyticOnNhd ℝ g univ ∧ g b≠0 ∧ ∀ s, f s=(s-b)^n • g s := by
  have ab := A b trivial
  have nt : ab.order≠⊤ := by
    intro top
    have eq := A.eq_of_eventuallyEq (show AnalyticOnNhd ℝ (fun _ : ℝ => (0:E)) univ from fun _ _ => analyticAt_const)
      (ab.order_eq_top_iff.mp top)
    obtain ⟨s,hs⟩ := nonzero
    exact hs (congrFun eq s)
  obtain ⟨v,av,vpos,rep⟩ := ab.order_ne_top_iff.mp nt
  let n := ab.order.toNat
  let g (s : ℝ) := if s=b then v b else ((s-b)^n)⁻¹ • f s
  have eq : g =ᶠ[𝓝 b] v := by
    filter_upwards [rep] with s hs
    by_cases h : s=b
    · simp [g,h]
    · change f s=(s-b)^n • v s at hs
      simp [g,h,hs,smul_smul,pow_ne_zero n (sub_ne_zero.mpr h)]
  refine ⟨n,g,?_,by simp [g,vpos],?_⟩
  · intro s _
    by_cases h : s=b
    · subst s;exact av.congr eq.symm
    · have near : g =ᶠ[𝓝 s] (fun x => ((x-b)^n)⁻¹ • f x) :=
        (eventually_ne_nhds h).mono fun x hx => if_neg hx
      exact (((analyticAt_id.sub analyticAt_const).pow n).inv (pow_ne_zero _ (sub_ne_zero.mpr h)) |>.smul (A s trivial)).congr near.symm
  · intro s
    by_cases h : s=b
    · subst s;simpa only [g,if_pos rfl] using! rep.self_of_nhds
    · simp [g,h,smul_smul,pow_ne_zero n (sub_ne_zero.mpr h)]

theorem separating_multiplier {f : ℝ → ℂ} (A : AnalyticOnNhd ℝ f univ)
    (apart : ∀ s ∈ Ioo (-1:ℝ) 1, f s≠0) :
    ∃ m : C(ℝ,ℂ), (∀ s, m s≠0) ∧ ∀ s ∈ Ioo (-1:ℝ) 1, (m s*f s).re≠0 := by
  have f0 := apart 0 (by constructor <;> norm_num)
  obtain ⟨n,g,ag,gl,fg⟩ := remove_zero A ⟨0,f0⟩ (-1)
  obtain ⟨k,h,ah,hr,gh⟩ := remove_zero ag ⟨-1,gl⟩ 1
  have all (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) : h s≠0 := by
    intro z
    by_cases l : s= -1
    · subst s;exact gl (by rw [gh,z,smul_zero])
    by_cases r : s=1
    · subst s;exact hr z
    exact apart s ⟨lt_of_le_of_ne hs.1 (Ne.symm l),lt_of_le_of_ne hs.2 r⟩ (by rw [fg,gh,z,smul_zero,smul_zero])
  let clip := projIcc (-1:ℝ) 1 (by norm_num)
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun x => (ah x trivial).continuousAt
  let m : C(ℝ,ℂ) := ⟨fun s => conj (h (clip s)),Complex.continuous_conj.comp
    (ch.comp (continuous_subtype_val.comp (LipschitzWith.projIcc (show (-1:ℝ)≤1 by norm_num)).continuous))⟩
  refine ⟨m,fun s => by change conj (h (clip s))≠0;simpa using! all _ (clip s).property,?_⟩
  intro s hs
  have clipEq : (clip s).val=s := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hs))
  change (conj (h (clip s))*f s).re≠0
  rw [clipEq,fg,gh,smul_smul,mul_smul_comm,Complex.conj_mul']
  simp only [Complex.real_smul,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hs.1.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hs.2.ne)))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (all s (Ioo_subset_Icc_self hs))))
end Trefoil.Planar
