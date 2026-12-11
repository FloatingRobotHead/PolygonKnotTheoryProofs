module

public import KnotRemanence.GenericIncidenceDimension
public import KnotRemanence.TangentIncidenceDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [SecondCountableTopology W]

theorem passive_tangent_chart_incidence_dimH_le {r : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) :
    dimH {p : (W × (Fin 2 → ℝ)) × (Fin r → ℝ) |
      sourceVelocity γ (p.1.2 0) c ≠ 0 ∧ ∀ i,
        planeEquation γ (analyticTangentNormal γ a b c p.1.2)
          (normalValue (analyticTangentNormal γ a b c p.1.2) (γ (p.1.2 0))) (p.2 i) = 0} ≤ Module.finrank ℝ (W × (Fin 2 → ℝ)) := by
  have ho (y : W × (Fin 2 → ℝ)) : AnalyticAt ℝ
      (fun z => normalValue (analyticTangentNormal γ a b c z.2) (γ (z.2 0))) y := by
    have hg (i : Fin 3) : AnalyticAt ℝ (fun z : W × (Fin 2 → ℝ) => γ (z.2 0) i) y :=
      (hγ i _).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp (ContinuousLinearMap.snd ℝ W _)).analyticAt y)
    have hp (i : Fin 3) := ((analytic_analyticTangentNormal γ hγ a b c i y.2).comp (f := Prod.snd) analyticAt_snd).mul (hg i)
    exact ((hp 0).add (hp 1)).add (hp 2)
  have hdim := nonplanar_plane_incidence_dimH_le_of_base (Y := W × (Fin 2 → ℝ)) (r := r) γ hγ hn
    (fun _ y => analyticTangentNormal γ a b c y.2)
    (fun _ y => normalValue (analyticTangentNormal γ a b c y.2) (γ (y.2 0)))
    (fun _ i y => (analytic_analyticTangentNormal γ hγ a b c i y.2).comp (f := Prod.snd) analyticAt_snd) (fun _ => ho)
  refine (dimH_mono ?_).trans (by simpa using hdim)
  intro p hp i
  exact ⟨polynomialTangentNormal_nonzero _ a b c _ hab hac hp.1, hp.2 i⟩

/-- All configurations consisting of a regular source point and finitely many
companions in a plane tangent there form a locus of dimension at most two. -/
theorem passive_tangent_plane_companion_dimH_le {r : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ)) :
    dimH {p : (W × ℝ) × (Fin r → ℝ) | sourceVelocity γ p.1.2 ≠ 0 ∧
      ∃ N : Fin 3 → ℝ, N ≠ 0 ∧ normalValue N (sourceVelocity γ p.1.2) = 0 ∧
        ∀ i, planeEquation γ N (normalValue N (γ p.1.2)) (p.2 i) = 0} ≤ Module.finrank ℝ (W × (Fin 2 → ℝ)) := by
  let S (a b c : Fin 3) : Set ((W × (Fin 2 → ℝ)) × (Fin r → ℝ)) :=
    {p | a ≠ b ∧ a ≠ c ∧ sourceVelocity γ (p.1.2 0) c ≠ 0 ∧ ∀ i,
      planeEquation γ (analyticTangentNormal γ a b c p.1.2)
        (normalValue (analyticTangentNormal γ a b c p.1.2) (γ (p.1.2 0))) (p.2 i) = 0}
  let L : ((W × (Fin 2 → ℝ)) × (Fin r → ℝ)) →L[ℝ] ((W × ℝ) × (Fin r → ℝ)) :=
    { toFun := fun p => ((p.1.1, p.1.2 0), p.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := by fun_prop }
  have hS (a b c : Fin 3) : dimH (S a b c) ≤ Module.finrank ℝ (W × (Fin 2 → ℝ)) := by
    by_cases hab : a = b
    · have he : S a b c = ∅ := by ext p; simp [S, hab]
      simp [he]
    by_cases hac : a = c
    · have he : S a b c = ∅ := by ext p; simp [S, hac]
      simp [he]
    apply le_trans (dimH_mono (s := S a b c) ?_)
      (passive_tangent_chart_incidence_dimH_le γ hγ hn a b c hab hac)
    intro p hp
    exact hp.2.2
  have him : dimH (⋃ a, ⋃ b, ⋃ c, L '' S a b c) ≤ Module.finrank ℝ (W × (Fin 2 → ℝ)) := by
    rw [dimH_iUnion]
    apply iSup_le
    intro a
    rw [dimH_iUnion]
    apply iSup_le
    intro b
    rw [dimH_iUnion]
    exact iSup_le (fun c => (L.lipschitzWith.dimH_image_le (S a b c)).trans (hS a b c))
  refine (dimH_mono ?_).trans him
  rintro ⟨⟨w, t⟩, x⟩ ⟨hv, N, hN, hperp, hx⟩
  obtain ⟨a, b, c, u, scale, hab, hac, hbc, hc, hs, he⟩ :=
    polynomial_tangent_plane_chart_cover N (sourceVelocity γ t) hN hv hperp
  apply mem_iUnion.mpr
  refine ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, ?_⟩⟩⟩
  refine ⟨((w, ![t, u]), x), ?_, rfl⟩
  refine ⟨hab, hac, hc, fun i => ?_⟩
  have hz := hx i
  rw [he] at hz
  exact (planeEquation_scaled_zero_iff γ _ (γ t) scale (x i) hs).mp hz


end
end KnotRemanence
