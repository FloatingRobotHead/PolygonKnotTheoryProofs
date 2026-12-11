import TrexagonCompat
import TwoExteriorArcs

namespace TrexagonTransfer.PlanarBand.Direct
open Set Trefoil
noncomputable section

noncomputable def FiniteSegments (A : Set Space) : Prop :=
  ∃ (n : ℕ) (p q : Fin n → Space), A = ⋃ i, segment ℝ (p i) (q i)

private theorem three_fibers (f : Fin 3 → Space →ₗ[ℝ] ℝ) (c : Fin 3 → ℝ) :
    Polyhedral {x | ∀ i, f i x = c i} := by
  convert! (Polyhedral.fiber (f 0) (c 0)).inter ((Polyhedral.fiber (f 1) (c 1)).inter
    (Polyhedral.fiber (f 2) (c 2))) using 1
  ext x
  simp [Fin.forall_fin_succ]

theorem segment_polyhedral (a b : Space) : Polyhedral (segment ℝ a b) := by
  let pr (i : Fin 3) := (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap
  by_cases eq : a=b
  · subst b
    rw [segment_same]
    convert! three_fibers pr (fun i => a i) using 1
    ext x
    exact ⟨fun h _ => congrArg _ (mem_singleton_iff.mp h),fun h => mem_singleton_iff.mpr (by ext i; exact h i)⟩
  obtain ⟨j,diff⟩ : ∃ j, b j ≠ a j := by
    by_contra! all
    exact eq (by ext i; exact (all i).symm)
  let d (i : Fin 3) := b i-a i
  let f (i : Fin 3) := (d j) • pr i - (d i) • pr j
  have nonzero : d j ≠ 0 := sub_ne_zero.mpr diff
  have point (i : Fin 3) (x : Space) : f i x = d j * x i - d i * x j := rfl
  convert! (Polyhedral.interval (pr j) (min (a j) (b j)) (max (a j) (b j))).inter
    (three_fibers f (fun i => f i a)) using 1
  ext x
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have val (i) : (AffineMap.lineMap a b t) i = a i+t*d i := by
      simp [AffineMap.lineMap_apply_module,d]; ring
    refine ⟨?_,fun i => ?_⟩
    · change min (a j) (b j) ≤ (AffineMap.lineMap a b t) j ∧ (AffineMap.lineMap a b t) j ≤ max (a j) (b j)
      rw [val]
      rcases le_total (a j) (b j) with le|le
      · rw [min_eq_left le,max_eq_right le]; dsimp [d]; constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr le), mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr le)]
      · rw [min_eq_right le,max_eq_left le]; dsimp [d]; constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr le), mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr le)]
    · rw [point,point,val,val]; ring
  · rintro ⟨bounds,equations⟩
    let t := (x j-a j)/d j
    have hmul : t*d j=x j-a j := div_mul_cancel₀ _ nonzero
    refine ⟨t,?_,?_⟩
    · change min (a j) (b j) ≤ x j ∧ x j ≤ max (a j) (b j) at bounds
      rcases lt_or_gt_of_ne diff with le|le
      · rw [min_eq_right le.le,max_eq_left le.le] at bounds
        exact ⟨(div_nonneg_iff.mpr (.inr ⟨sub_nonpos.mpr bounds.2,sub_nonpos.mpr le.le⟩)),
          (div_le_one_of_neg (sub_neg.mpr le)).mpr (sub_le_sub_right bounds.1 _)⟩
      · rw [min_eq_left le.le,max_eq_right le.le] at bounds
        exact ⟨div_nonneg (sub_nonneg.mpr bounds.1) (sub_nonneg.mpr le.le),
          (div_le_one (sub_pos.mpr le)).mpr (sub_le_sub_right bounds.2 _)⟩
    · ext i
      have e := equations i
      rw [point,point] at e
      have h : (a i+t*d i-x i) * d j = 0 := by linear_combination (-1)*e + (d i)*hmul
      have cancel := (mul_eq_zero.mp h).resolve_right nonzero
      simp [AffineMap.lineMap_apply_module,d] at cancel ⊢
      linarith

theorem FiniteSegments.polyhedral {A : Set Space} (h : FiniteSegments A) : Polyhedral A := by
  obtain ⟨n,p,q,rfl⟩ := h
  have union (s : Finset (Fin n)) : Polyhedral (⋃ i ∈ s, segment ℝ (p i) (q i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using! (Polyhedral.empty : Polyhedral (∅ : Set Space))
    | @insert i s hi ih => simpa using! (segment_polyhedral (p i) (q i)).union ih
  simpa using! union Finset.univ

end
end TrexagonTransfer.PlanarBand.Direct
