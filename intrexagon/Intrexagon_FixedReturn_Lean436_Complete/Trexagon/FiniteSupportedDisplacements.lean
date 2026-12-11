import TrexagonCompat
import Trefoil.Ambient

namespace Trefoil.Nondevelopable
open Set
open scoped NNReal
noncomputable section

theorem finite_supported_displacement_motion {ι : Type*} [Fintype ι]
    (A : ι → Set Space) (apart : Pairwise (fun i j => Disjoint (A i) (A j)))
    (D : ι → Space → Space) (c : ι → ℝ≥0) (u : ι → ℝ)
    (lip : ∀ i, LipschitzWith (c i) (D i))
    (bounded : ∀ i x, ‖D i x‖≤u i)
    (supported : ∀ i x, x∉A i → D i x=0)
    (small : (∑ i, c i)<1) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, H t x=x+(t:ℝ) • ∑ i, D i x) ∧
      (∀ i t x, x∈A i → H t x=x+(t:ℝ) • D i x) ∧
      (∀ t x, x∉⋃ i, A i → H t x=x) ∧
      (∀ t x, dist (H t x) x≤∑ i, u i) ∧
      LipschitzWith (∑ i, c i) (fun x => H 1 x-x) := by
  classical
  let d (x : Space) := ∑ i, D i x
  have lipschitz : LipschitzWith (∑ i, c i) d := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (∑ i, D i x) (∑ i, D i y)≤_
    rw [dist_eq_norm,←Finset.sum_sub_distrib]
    calc
      ‖∑ i, (D i x-D i y)‖ ≤ ∑ i, ‖D i x-D i y‖ := norm_sum_le ..
      _ ≤ ∑ i, (c i:ℝ)*dist x y := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [←dist_eq_norm] using! (lip i).dist_le_mul x y
      _ = (↑(∑ i, c i))*dist x y := by simp [Finset.sum_mul]
  have uniform (x : Space) : ‖d x‖≤∑ i, u i :=
    (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => bounded i x))
  have on_support (i : ι) (x : Space) (hx : x∈A i) : d x=D i x := by
    apply Finset.sum_eq_single i
    · intro j _ different
      apply supported j x
      intro hj
      exact disjoint_left.mp (apart different) hj hx
    · simp
  obtain ⟨H,forward,backward,formula⟩ := small_displacement_motion small lipschitz
  refine ⟨H,forward,backward,?_,formula,?_,?_,?_,?_⟩
  · intro x; simp [formula]
  · intro i t x hx; rw [formula,on_support i x hx]
  · intro t x hx
    have zero : d x=0 := Finset.sum_eq_zero (fun i _ => supported i x
      (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)))
    simp [formula,zero]
  · intro t x
    rw [formula,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg (d x)) t.property.2).trans (uniform x)
  · simpa [formula] using! lipschitz

end
end Trefoil.Nondevelopable
