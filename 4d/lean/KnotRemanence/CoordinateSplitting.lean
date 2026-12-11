module

public import KnotRemanence.PassiveCollinearDimension
public import KnotRemanence.BadConfigurations

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

/-- Separate selected coordinates from all passive coordinates. -/
def splitCoordinates {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) :
    (Fin n → ℝ) ≃L[ℝ] (({i : Fin n // i ∉ range q} → ℝ) × (Fin k → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => (fun i => u i.val, fun j => u (q j))
      invFun := fun p i => if h : i ∈ range q then p.2 h.choose else p.1 ⟨i,h⟩
      left_inv := by
        intro u
        ext i
        dsimp
        split_ifs with h
        · rw [h.choose_spec]
        · rfl
      right_inv := by
        rintro ⟨w,x⟩
        apply Prod.ext
        · funext i
          simp only [i.property, dite_false]
        · funext j
          have h : q j ∈ range q := mem_range_self j
          simp only [h, dite_true]
          congr 1
          exact hq h.choose_spec
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem splitCoordinates_apply {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q)
    (u : Fin n → ℝ) : splitCoordinates q hq u = (fun i => u i.val, fun j => u (q j)) := rfl

theorem passive_coordinate_finrank {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) :
    Module.finrank ℝ ({i : Fin n // i ∉ range q} → ℝ) = n - k := by
  have hr : Fintype.card (range q) = k := by
    simpa using Fintype.card_congr (Equiv.ofInjective q hq).symm
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
    Fintype.card_fin, hr]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

def tripleParameterEquiv : (W × (Fin 3 → ℝ)) ≃L[ℝ] (((W × ℝ) × ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (((p.1,p.2 0),p.2 1),p.2 2)
      invFun := fun p => (p.1.1.1, ![p.1.1.2,p.1.2,p.2])
      left_inv := by
        rintro ⟨w,x⟩
        apply Prod.ext
        · rfl
        · ext i
          fin_cases i <;> rfl
      right_inv := by intro p; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem tripleParameterEquiv_apply (p : W × (Fin 3 → ℝ)) :
    tripleParameterEquiv p = (((p.1,p.2 0),p.2 1),p.2 2) := rfl

/-- The actual indexed triple locus, with all other polygon coordinates free,
has codimension at least two whenever its three source points are distinct. -/
theorem indexed_collinear_dimH_le {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (q : Fin 3 → Fin n) (hq : Function.Injective q) :
    dimH {u : Fin n → ℝ | γ (u (q 1)) ≠ γ (u (q 0)) ∧
      γ (u (q 2)) ≠ γ (u (q 0)) ∧ γ (u (q 2)) ≠ γ (u (q 1)) ∧
      sourceVelocity γ (u (q 0)) ≠ 0 ∧ tripleNormal γ q u = 0} ≤ (n-2 : ℕ) := by
  let W := {i : Fin n // i ∉ range q} → ℝ
  let e := (splitCoordinates q hq).trans (tripleParameterEquiv (W := W))
  let S : Set (((W × ℝ) × ℝ) × ℝ) :=
    {p | γ p.1.2 ≠ γ p.1.1.2 ∧ γ p.2 ≠ γ p.1.1.2 ∧ γ p.2 ≠ γ p.1.2 ∧
      sourceVelocity γ p.1.1.2 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0}
  have hsub : {u : Fin n → ℝ | γ (u (q 1)) ≠ γ (u (q 0)) ∧
      γ (u (q 2)) ≠ γ (u (q 0)) ∧ γ (u (q 2)) ≠ γ (u (q 1)) ∧
      sourceVelocity γ (u (q 0)) ≠ 0 ∧ tripleNormal γ q u = 0} ⊆ e.symm '' S := by
    intro u hu
    exact ⟨e u, hu, e.symm_apply_apply u⟩
  have hk : 3 ≤ n := by
    simpa using Fintype.card_le_of_injective q hq
  have hr : Module.finrank ℝ (W × ℝ) = n-2 := by
    rw [Module.finrank_prod, Module.finrank_self]
    change Module.finrank ℝ ({i : Fin n // i ∉ range q} → ℝ) + 1 = n-2
    rw [passive_coordinate_finrank q hq]
    omega
  calc
    _ ≤ dimH (e.symm '' S) := dimH_mono hsub
    _ ≤ dimH S := e.symm.toContinuousLinearMap.lipschitzWith.dimH_image_le S
    _ ≤ Module.finrank ℝ (W × ℝ) := passive_collinear_dimH_le γ hγ hn
    _ = (n-2 : ℕ) := by rw [hr]


/-- The full finite union of indexed collinearity loci has the same bound on
any region of distinct source points. Coincident-point diagonals are excluded
explicitly; no dimension assertion is assumed. -/
theorem localized_collinear_dimH_le {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (K : Set (Fin n → ℝ)) (hi : ∀ u ∈ K, Function.Injective (fun i => γ (u i)))
    (hv : ∀ u ∈ K, ∀ i, sourceVelocity γ (u i) ≠ 0) :
    dimH (K ∩ collinearConfigurations γ n) ≤ (n-2 : ℕ) := by
  let S (q : {q : Fin 3 → Fin n // Function.Injective q}) : Set (Fin n → ℝ) :=
    {u | γ (u (q.val 1)) ≠ γ (u (q.val 0)) ∧
      γ (u (q.val 2)) ≠ γ (u (q.val 0)) ∧ γ (u (q.val 2)) ≠ γ (u (q.val 1)) ∧
      sourceVelocity γ (u (q.val 0)) ≠ 0 ∧ tripleNormal γ q.val u = 0}
  have hsub : K ∩ collinearConfigurations γ n ⊆ ⋃ q, S q := by
    intro u hu
    obtain ⟨q,hq⟩ := mem_iUnion.mp hu.2
    apply mem_iUnion.mpr
    refine ⟨q, ?_⟩
    exact ⟨(hi u hu.1).ne (q.property.ne (by decide)),
      (hi u hu.1).ne (q.property.ne (by decide)),
      (hi u hu.1).ne (q.property.ne (by decide)), hv u hu.1 _, hq⟩
  apply (dimH_mono hsub).trans
  rw [dimH_iUnion]
  exact iSup_le (fun q => indexed_collinear_dimH_le γ hγ hn q.val q.property)

end
end KnotRemanence
