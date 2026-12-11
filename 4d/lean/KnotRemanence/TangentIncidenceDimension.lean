module

public import KnotRemanence.PlaneIncidenceDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

/-- A denominator-free version of the tangent-plane normal charts. -/
def polynomialTangentNormal (v : Fin 3 → ℝ) (a b c : Fin 3) (r : ℝ) : Fin 3 → ℝ :=
  Function.update (Function.update (Function.update 0 a (v c)) b (r * v c)) c
    (-(v a + r * v b))

theorem polynomialTangentNormal_eq_scaled (v : Fin 3 → ℝ) (a b c : Fin 3) (r : ℝ)
    (hc : v c ≠ 0) :
    polynomialTangentNormal v a b c r = v c • tangentNormalChart v a b c r := by
  funext j
  by_cases hjc : j = c
  · subst j
    simp [polynomialTangentNormal, tangentNormalChart, Pi.smul_apply, smul_eq_mul]
    field_simp
  · by_cases hjb : j = b
    · subst j
      simp [polynomialTangentNormal, tangentNormalChart, Function.update_of_ne hjc,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    · by_cases hja : j = a
      · subst j
        simp [polynomialTangentNormal, tangentNormalChart, Function.update_of_ne hjc,
          Function.update_of_ne hjb, Pi.smul_apply, smul_eq_mul]
      · simp [polynomialTangentNormal, tangentNormalChart, Function.update_of_ne hjc,
          Function.update_of_ne hjb, Function.update_of_ne hja, Pi.smul_apply, smul_eq_mul]

theorem polynomialTangentNormal_nonzero (v : Fin 3 → ℝ) (a b c : Fin 3) (r : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hc : v c ≠ 0) :
    polynomialTangentNormal v a b c r ≠ 0 := by
  rw [polynomialTangentNormal_eq_scaled v a b c r hc]
  exact smul_ne_zero hc (tangentNormalChart_nonzero v a b c r hab hac)

theorem polynomial_tangent_plane_chart_cover (N v : Fin 3 → ℝ)
    (hN : N ≠ 0) (hv : v ≠ 0) (hperp : normalValue N v = 0) :
    ∃ (a b c : Fin 3) (r scale : ℝ), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      v c ≠ 0 ∧ scale ≠ 0 ∧ N = scale • polynomialTangentNormal v a b c r := by
  obtain ⟨a, b, c, r, scale, hab, hac, hbc, hc, hs, he⟩ :=
    tangent_plane_chart_cover N v hN hv hperp
  refine ⟨a, b, c, r, scale / v c, hab, hac, hbc, hc, div_ne_zero hs hc, ?_⟩
  rw [polynomialTangentNormal_eq_scaled v a b c r hc, smul_smul, div_mul_cancel₀ _ hc]
  exact he

def sourceVelocity (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i => deriv (fun s => γ s i) t

def analyticTangentNormal (γ : ℝ → Fin 3 → ℝ) (a b c : Fin 3)
    (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  polynomialTangentNormal (sourceVelocity γ (y 0)) a b c (y 1)

theorem analytic_analyticTangentNormal (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (a b c : Fin 3) (i : Fin 3)
    (y : Fin 2 → ℝ) : AnalyticAt ℝ (fun z => analyticTangentNormal γ a b c z i) y := by
  have hv (j : Fin 3) : AnalyticAt ℝ (fun z : Fin 2 → ℝ => sourceVelocity γ (z 0) j) y :=
    (hγ j _).deriv.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt y)
  have hr : AnalyticAt ℝ (fun z : Fin 2 → ℝ => z 1) y :=
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt y
  by_cases hic : i = c
  · subst i
    have hh : AnalyticAt ℝ (fun z : Fin 2 → ℝ =>
        -(sourceVelocity γ (z 0) a + z 1 * sourceVelocity γ (z 0) b)) y :=
      ((hv a).add (hr.mul (hv b))).neg
    simpa only [analyticTangentNormal, polynomialTangentNormal, Function.update_self] using hh
  · by_cases hib : i = b
    · subst i
      have hh : AnalyticAt ℝ (fun z : Fin 2 → ℝ => z 1 * sourceVelocity γ (z 0) c) y :=
        hr.mul (hv c)
      simpa only [analyticTangentNormal, polynomialTangentNormal, Function.update_of_ne hic,
        Function.update_self] using hh
    · by_cases hia : i = a
      · subst i
        simpa [analyticTangentNormal, polynomialTangentNormal, Function.update_of_ne hic,
          Function.update_of_ne hib] using hv c
      · simpa [analyticTangentNormal, polynomialTangentNormal, Function.update_of_ne hic,
          Function.update_of_ne hib, Function.update_of_ne hia] using
          (analyticAt_const : AnalyticAt ℝ (fun _ : Fin 2 → ℝ => (0 : ℝ)) y)

/-- In each tangent-plane chart, any number of companion points gives an
incidence locus of dimension at most two: contact point and normal parameter. -/
theorem tangent_chart_incidence_dimH_le {r : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ))
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) :
    dimH {p : (Fin 2 → ℝ) × (Fin r → ℝ) |
      sourceVelocity γ (p.1 0) c ≠ 0 ∧ ∀ i,
        planeEquation γ (analyticTangentNormal γ a b c p.1)
          (normalValue (analyticTangentNormal γ a b c p.1) (γ (p.1 0))) (p.2 i) = 0} ≤ 2 := by
  have ho (y : Fin 2 → ℝ) : AnalyticAt ℝ
      (fun z => normalValue (analyticTangentNormal γ a b c z) (γ (z 0))) y := by
    have hg (i : Fin 3) : AnalyticAt ℝ (fun z : Fin 2 → ℝ => γ (z 0) i) y :=
      (hγ i _).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt y)
    have hp (i : Fin 3) := (analytic_analyticTangentNormal γ hγ a b c i y).mul (hg i)
    exact ((hp 0).add (hp 1)).add (hp 2)
  have hdim := nonplanar_plane_incidence_dimH_le (r := r) γ hγ hn
    (fun _ => analyticTangentNormal γ a b c)
    (fun _ y => normalValue (analyticTangentNormal γ a b c y) (γ (y 0)))
    (fun _ => analytic_analyticTangentNormal γ hγ a b c) (fun _ => ho)
  refine (dimH_mono ?_).trans (by simpa using hdim)
  intro p hp i
  exact ⟨polynomialTangentNormal_nonzero _ a b c _ hab hac hp.1, hp.2 i⟩

/-- All configurations consisting of a regular source point and finitely many
companions in a plane tangent there form a locus of dimension at most two. -/
theorem tangent_plane_companion_dimH_le {r : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hn : ¬ Coplanar ℝ (range γ)) :
    dimH {p : ℝ × (Fin r → ℝ) | sourceVelocity γ p.1 ≠ 0 ∧
      ∃ N : Fin 3 → ℝ, N ≠ 0 ∧ normalValue N (sourceVelocity γ p.1) = 0 ∧
        ∀ i, planeEquation γ N (normalValue N (γ p.1)) (p.2 i) = 0} ≤ 2 := by
  let S (a b c : Fin 3) : Set ((Fin 2 → ℝ) × (Fin r → ℝ)) :=
    {p | a ≠ b ∧ a ≠ c ∧ sourceVelocity γ (p.1 0) c ≠ 0 ∧ ∀ i,
      planeEquation γ (analyticTangentNormal γ a b c p.1)
        (normalValue (analyticTangentNormal γ a b c p.1) (γ (p.1 0))) (p.2 i) = 0}
  let L : ((Fin 2 → ℝ) × (Fin r → ℝ)) →L[ℝ] (ℝ × (Fin r → ℝ)) :=
    ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have hS (a b c : Fin 3) : dimH (S a b c) ≤ 2 := by
    by_cases hab : a = b
    · have he : S a b c = ∅ := by ext p; simp [S, hab]
      simp [he]
    by_cases hac : a = c
    · have he : S a b c = ∅ := by ext p; simp [S, hac]
      simp [he]
    apply le_trans (dimH_mono (s := S a b c) ?_)
      (tangent_chart_incidence_dimH_le γ hγ hn a b c hab hac)
    intro p hp
    exact hp.2.2
  have him : dimH (⋃ a, ⋃ b, ⋃ c, L '' S a b c) ≤ 2 := by
    rw [dimH_iUnion]
    apply iSup_le
    intro a
    rw [dimH_iUnion]
    apply iSup_le
    intro b
    rw [dimH_iUnion]
    exact iSup_le (fun c => (L.lipschitzWith.dimH_image_le (S a b c)).trans (hS a b c))
  refine (dimH_mono ?_).trans him
  rintro ⟨t, x⟩ ⟨hv, N, hN, hperp, hx⟩
  obtain ⟨a, b, c, u, scale, hab, hac, hbc, hc, hs, he⟩ :=
    polynomial_tangent_plane_chart_cover N (sourceVelocity γ t) hN hv hperp
  apply mem_iUnion.mpr
  refine ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, ?_⟩⟩⟩
  refine ⟨(![t, u], x), ?_, rfl⟩
  refine ⟨hab, hac, hc, fun i => ?_⟩
  have hz := hx i
  rw [he] at hz
  exact (planeEquation_scaled_zero_iff γ _ (γ t) scale (x i) hs).mp hz

end
end KnotRemanence
