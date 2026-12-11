import TrexagonCompat
import Mathlib.Analysis.Calculus.FDeriv.Add
namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Filter
open scoped Topology

theorem chord_level_under_fixed_germ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W J : X ≃ₜ X} {r : ℝ} (chord : ℝ → X) (direction : X)
    (unique : {v∈Icc (0:ℝ) 1 | ‖W (chord v)‖=r}.Subsingleton)
    (regular : ∀ v∈Ioo (0:ℝ) 1, ‖W (chord v)‖=r →
      ∃ L : X →L[ℝ] ℝ, HasStrictFDerivAt (fun x => ‖W x‖) L (chord v) ∧ L direction≠0)
    (fixed : ∀ v ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 (chord v), J y=y) :
    {v∈Icc (0:ℝ) 1 | ‖(J.trans W) (chord v)‖=r}.Subsingleton ∧
    (∀ v ∈ Ioo (0:ℝ) 1, ‖(J.trans W) (chord v)‖=r →
      ∃ L : X →L[ℝ] ℝ, HasStrictFDerivAt (fun x => ‖(J.trans W) x‖) L (chord v) ∧ L direction≠0) := by
  have value (v) (hv : v∈Icc (0:ℝ) 1) :
      ‖(J.trans W) (chord v)‖ = ‖W (chord v)‖ :=
    congrArg (fun x => ‖W x‖) (fixed v hv).self_of_nhds
  constructor
  · rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
    exact unique ⟨hx,(value x hx).symm.trans ex⟩ ⟨hy,(value y hy).symm.trans ey⟩
  · intro v hv lev
    have hc := Ioo_subset_Icc_self hv
    obtain ⟨L,der,slope⟩ := regular v hv ((value v hc).symm.trans lev)
    refine ⟨L,der.congr_of_eventuallyEq ?_,slope⟩
    filter_upwards [fixed v hc] with x h
    simp [Homeomorph.trans_apply, h]

end Trefoil.OneHole.Extraction.DirectAligned
