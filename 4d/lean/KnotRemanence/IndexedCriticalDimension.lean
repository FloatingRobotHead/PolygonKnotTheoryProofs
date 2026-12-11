module

public import KnotRemanence.CoordinateSplitting
public import KnotRemanence.PassiveTangentDimension
public import KnotRemanence.QuadrupleReordering

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def quadrupleParameterEquiv : (W × (Fin 4 → ℝ)) ≃L[ℝ] ((W × ℝ) × (Fin 3 → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p.1,p.2 3),fun i => p.2 i.castSucc)
      invFun := fun p => (p.1.1, ![p.2 0,p.2 1,p.2 2,p.1.2])
      left_inv := by
        rintro ⟨w,x⟩
        apply Prod.ext
        · rfl
        · ext i
          fin_cases i <;> rfl
      right_inv := by
        rintro ⟨⟨w,t⟩,x⟩
        apply Prod.ext
        · rfl
        · ext i
          fin_cases i <;> rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def indexedTangentLocus {n : ℕ} (γ : ℝ → Fin 3 → ℝ) (q : Fin 4 → Fin n) : Set (Fin n → ℝ) :=
  {u | sourceVelocity γ (u (q 3)) ≠ 0 ∧ ∃ N : Fin 3 → ℝ, N ≠ 0 ∧
    normalValue N (sourceVelocity γ (u (q 3))) = 0 ∧ ∀ i : Fin 3,
      planeEquation γ N (normalValue N (γ (u (q 3)))) (u (q i.castSucc)) = 0}

theorem indexed_tangent_dimH_le {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (q : Fin 4 → Fin n) (hq : Function.Injective q) :
    dimH (indexedTangentLocus γ q) ≤ (n-2 : ℕ) := by
  let W := {i : Fin n // i ∉ range q} → ℝ
  let e := (splitCoordinates q hq).trans (quadrupleParameterEquiv (W := W))
  let S : Set ((W × ℝ) × (Fin 3 → ℝ)) := {p | sourceVelocity γ p.1.2 ≠ 0 ∧
    ∃ N : Fin 3 → ℝ, N ≠ 0 ∧ normalValue N (sourceVelocity γ p.1.2) = 0 ∧
      ∀ i, planeEquation γ N (normalValue N (γ p.1.2)) (p.2 i) = 0}
  have hsub : indexedTangentLocus γ q ⊆ e.symm '' S := by
    intro u hu
    exact ⟨e u, hu, e.symm_apply_apply u⟩
  have hk : 4 ≤ n := by simpa using Fintype.card_le_of_injective q hq
  have hr : Module.finrank ℝ (W × (Fin 2 → ℝ)) = n-2 := by
    rw [Module.finrank_prod, show Module.finrank ℝ (Fin 2 → ℝ) = 2 by simp]
    change Module.finrank ℝ ({i : Fin n // i ∉ range q} → ℝ) + 2 = n-2
    rw [passive_coordinate_finrank q hq]
    omega
  calc
    _ ≤ dimH (e.symm '' S) := dimH_mono hsub
    _ ≤ dimH S := e.symm.toContinuousLinearMap.lipschitzWith.dimH_image_le S
    _ ≤ Module.finrank ℝ (W × (Fin 2 → ℝ)) := passive_tangent_plane_companion_dimH_le γ hγ hn
    _ = (n-2 : ℕ) := by rw [hr]

theorem off_collinear_normal_ne_zero {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (u : Fin n → ℝ) (hu : u ∉ collinearConfigurations γ n)
    (q : Fin 3 → Fin n) (hq : Function.Injective q) : tripleNormal γ q u ≠ 0 := by
  intro h
  exact hu (mem_iUnion.mpr ⟨⟨q,hq⟩, h⟩)

theorem critical_last_mem_tangent {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (q : Fin 4 → Fin n)
    (hq : Function.Injective q) (u : Fin n → ℝ)
    (hu : u ∉ collinearConfigurations γ n) (hv : sourceVelocity γ (u (q 3)) ≠ 0)
    (hz : configurationVolume γ q u = 0) (hd : coordinateVolumeDerivative γ q (q 3) u = 0) :
    u ∈ indexedTangentLocus γ q := by
  let N := crossProduct (γ (u (q 1)) - γ (u (q 0))) (γ (u (q 2)) - γ (u (q 0)))
  have hN : N ≠ 0 := off_collinear_normal_ne_zero γ u hu
    (fun i : Fin 3 => q i.castSucc) (hq.comp (Fin.castSucc_injective 3))
  have hperp : normalValue N (sourceVelocity γ (u (q 3))) = 0 := by
    rw [normalValue_cross_eq_scalarTriple]
    rwa [last_coordinateVolumeDerivative γ hγ q hq u] at hd
  have he : normalValue N (γ (u (q 3))) = normalValue N (γ (u (q 0))) := by
    have he := (scalarTriple_eq_planeEquation γ (γ (u (q 0))) (γ (u (q 1)))
      (γ (u (q 2))) (u (q 3)))
    change configurationVolume γ q u = planeEquation γ N (normalValue N (γ (u (q 0)))) (u (q 3)) at he
    rw [hz] at he
    exact sub_eq_zero.mp he.symm
  have hc := normalValue_cross_companions (γ (u (q 0))) (γ (u (q 1))) (γ (u (q 2)))
  refine ⟨hv, N, hN, hperp, ?_⟩
  intro i
  change normalValue N (γ (u (q i.castSucc))) - normalValue N (γ (u (q 3))) = 0
  rw [he]
  fin_cases i
  · exact sub_self _
  · exact sub_eq_zero.mpr hc.1
  · exact sub_eq_zero.mpr hc.2

theorem localized_critical_dimH_le {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (K : Set (Fin n → ℝ)) (hi : ∀ u ∈ K, Function.Injective (fun i => γ (u i)))
    (hv : ∀ u ∈ K, ∀ i, sourceVelocity γ (u i) ≠ 0) :
    dimH (K ∩ criticalConfigurations γ n) ≤ (n-2 : ℕ) := by
  have hsub : K ∩ criticalConfigurations γ n ⊆ (K ∩ collinearConfigurations γ n) ∪
      ⋃ q : QuadrupleIndex n, indexedTangentLocus γ q.val := by
    intro u hu
    by_cases hc : u ∈ collinearConfigurations γ n
    · exact Or.inl ⟨hu.1,hc⟩
    apply Or.inr
    obtain ⟨q,hq⟩ := mem_iUnion.mp hu.2
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    obtain ⟨i,hi⟩ := j.property
    have hd : coordinateVolumeDerivative γ q.val (q.val i) u = 0 := by simpa only [hi] using hj.2
    let r := swapLast q.val i
    have hr := swapLast_injective q.val q.property i
    apply mem_iUnion.mpr
    refine ⟨⟨r,hr⟩, critical_last_mem_tangent γ hγ r hr u hc (hv u hu.1 _) ?_ ?_⟩
    · exact (configurationVolume_swapLast_zero_iff γ q.val i u).mpr hj.1
    · exact coordinateVolumeDerivative_swapLast_zero γ q.val i u hd
  apply (dimH_mono hsub).trans
  rw [dimH_union]
  apply max_le (localized_collinear_dimH_le γ hγ hn K hi hv)
  rw [dimH_iUnion]
  exact iSup_le (fun q => indexed_tangent_dimH_le γ hγ hn q.val q.property)

end
end KnotRemanence
