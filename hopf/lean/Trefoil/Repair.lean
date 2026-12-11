import TrexagonCompat
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Trefoil
open Set

theorem fill_normal_difference {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {C : Set X} (closed : IsClosed C) (old : C(C, ℂ)) (angle : C(C, ℝ))
    {R : ℝ} (hR : 0 < R) (size : ∀ x, ‖old x‖ ∈ Ioc 0 R)
    (polar : ∀ x, old x = (‖old x‖ : ℂ) * Complex.exp ((angle x : ℂ) * Complex.I)) :
    ∃ g : C(X, ℂ), (∀ x, g x ≠ 0 ∧ ‖g x‖ ≤ R) ∧ g.restrict C = old := by
  let rad : C(C, ℝ) := ⟨fun x => ‖old x‖, old.continuous.norm⟩
  obtain ⟨ρ, hρ, eqρ⟩ := rad.exists_restrict_eq_forall_mem_of_closed
    (t := Ioc 0 R) size ⟨R,hR,le_rfl⟩ closed
  obtain ⟨θ, eqθ⟩ := ContinuousMap.exists_restrict_eq closed angle
  let g : C(X, ℂ) := ⟨fun x => (ρ x : ℂ) * Complex.exp ((θ x : ℂ) * Complex.I), by fun_prop⟩
  refine ⟨g, ?_, ?_⟩
  · intro x
    have mag : ‖g x‖ = ρ x := by
      simp [g, norm_mul, Complex.norm_exp, Real.norm_eq_abs, abs_of_pos (hρ x).1]
    exact ⟨norm_pos_iff.mp (mag.symm ▸ (hρ x).1), mag ▸ (hρ x).2⟩
  · ext x
    have h₁ : ρ x = ‖old x‖ := DFunLike.congr_fun eqρ x
    have h₂ : θ x = angle x := DFunLike.congr_fun eqθ x
    change (ρ x : ℂ) * Complex.exp ((θ x : ℂ) * Complex.I) = old x
    rw [h₁, h₂, ← polar]

theorem repair_strand_graph {C : Set (ℝ × ℝ)} (closed : IsClosed C)
    (moving fixed : C(ℝ × ℝ, ℂ)) (angle : C(C, ℝ)) {R : ℝ} (hR : 0 < R)
    (size : ∀ x : C, ‖moving x - fixed x‖ ∈ Ioc 0 R)
    (polar : ∀ x : C, moving x - fixed x =
      (‖moving x - fixed x‖ : ℂ) * Complex.exp ((angle x : ℂ) * Complex.I)) :
    ∃ patch : C(ℝ × ℝ, ℂ), Set.EqOn patch moving C ∧
      (∀ x, patch x ≠ fixed x ∧ ‖patch x - fixed x‖ ≤ R) ∧
      ∀ time : ℝ, Function.Injective (fun x : ℝ => (x, patch (x,time))) ∧
        Disjoint (range (fun x : ℝ => (x, patch (x,time))))
          (range (fun x : ℝ => (x, fixed (x,time)))) := by
  obtain ⟨g, hg, hC⟩ := fill_normal_difference closed ((moving-fixed).restrict C)
    angle hR size polar
  refine ⟨fixed + g, ?_, ?_, ?_⟩
  · intro x hx
    have he : g x = moving x - fixed x := DFunLike.congr_fun hC ⟨x,hx⟩
    change fixed x + g x = moving x
    rw [he]; abel
  · intro x
    change fixed x + g x ≠ fixed x ∧ ‖fixed x + g x - fixed x‖ ≤ R
    simpa using! hg x
  · intro time
    refine ⟨fun x y h => congrArg Prod.fst h, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    have hxy : y = x := congrArg Prod.fst h
    subst y
    have he : fixed (x,time) = fixed (x,time) + g (x,time) := congrArg Prod.snd h
    exact (hg (x,time)).1 (by simpa using! he.symm)

end Trefoil
