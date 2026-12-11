module

public import KnotRemanence.CollinearDimension

@[expose] public section
namespace KnotRemanence
open Set MeasureTheory
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [SecondCountableTopology W]

def dropPassivePair : ((W × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.snd ℝ W ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

def dropPassiveTriple : (((W × ℝ) × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  (dropPassivePair.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

def dropPassiveLift : ((W × ℝ) × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) :=
  ((ContinuousLinearMap.snd ℝ W ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

theorem passive_collinear_lift_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) :
    dimH {p : (W × ℝ) × (Fin 3 → ℝ) | collinearResidual γ (dropPassiveLift p) = 0 ∧
      p.2 2 ≠ 0 ∧ p.2 2 ≠ 1 ∧ secantTangentDet γ (p.2 0, p.2 1) ≠ 0} ≤
        Module.finrank ℝ (W × ℝ) := by
  let F := collinearResidual γ ∘ (dropPassiveLift : ((W × ℝ) × (Fin 3 → ℝ)) →L[ℝ] _)
  have ha (p : (W × ℝ) × (Fin 3 → ℝ)) : AnalyticAt ℝ F p :=
    (analytic_collinearResidual γ hγ _ (mem_univ _)).comp
      (f := dropPassiveLift) (dropPassiveLift.analyticAt p)
  apply regular_vector_fiber_zero_dimH_le F _
  · exact fun _ hp => hp.1
  · exact fun p _ => ha p
  intro p hp
  have hd : fderiv ℝ F p = (fderiv ℝ (collinearResidual γ) (dropPassiveLift p)).comp
      (dropPassiveLift : ((W × ℝ) × (Fin 3 → ℝ)) →L[ℝ] _) := by
    exact ((analytic_collinearResidual γ hγ _ (mem_univ _)).differentiableAt.hasFDerivAt.comp
      p (dropPassiveLift.hasFDerivAt)).fderiv
  have he : vectorFiberDerivative (fderiv ℝ F p) =
      vectorFiberDerivative (fderiv ℝ (collinearResidual γ) (dropPassiveLift p)) := by
    rw [hd]
    ext z i
    rfl
  rw [he, collinearResidual_fiber_det γ hγ]
  exact mul_ne_zero (mul_ne_zero hp.2.1 (sub_ne_zero.mpr hp.2.2.1)) hp.2.2.2

theorem passive_critical_collinear_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) :
    dimH {p : ((W × ℝ) × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1.2 ∧ sourceVelocity γ p.1.1.2 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0 ∧
      secantTangentDet γ (dropPassivePair p.1) = 0} ≤ Module.finrank ℝ (W × ℝ) := by
  let S (j c : Fin 3) : Set (((W × ℝ) × ℝ) × ℝ) :=
    {p | (secantTangentDet γ (dropPassivePair p.1) = 0 ∧
        ∃ t, secantTangentDet γ (p.1.1.2, t) ≠ 0) ∧
      (collinearPlaneEquation γ j c (dropPassiveTriple p) = 0 ∧
        ∃ t, collinearPlaneEquation γ j c (dropPassivePair p.1, t) ≠ 0)}
  have hS (j c : Fin 3) : dimH (S j c) ≤ Module.finrank ℝ (W × ℝ) := by
    exact analytic_chained_fiber_zeros_dimH_le
      (fun p => secantTangentDet γ (dropPassivePair p))
      (fun p => collinearPlaneEquation γ j c (dropPassiveTriple p))
      (fun p _ => (analytic_secantTangentDet γ hγ _ (mem_univ _)).comp
        (f := dropPassivePair) (dropPassivePair.analyticAt p))
      (fun p _ => (analytic_collinearPlaneEquation γ hγ j c _ (mem_univ _)).comp
        (f := dropPassiveTriple) (dropPassiveTriple.analyticAt p))
  have hsub : {p : ((W × ℝ) × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1.2 ∧ sourceVelocity γ p.1.1.2 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0 ∧
      secantTangentDet γ (dropPassivePair p.1) = 0} ⊆ ⋃ j, ⋃ c, S j c := by
    intro p hp
    have hd : γ p.1.2 - γ p.1.1.2 ≠ 0 := sub_ne_zero.mpr hp.1
    obtain ⟨c, hc⟩ : ∃ c, (γ p.1.2 - γ p.1.1.2) c ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ c := exists_ne c
    apply mem_iUnion.mpr
    refine ⟨j, mem_iUnion.mpr ⟨c, ?_⟩⟩
    refine ⟨⟨hp.2.2.2, ?_⟩, ⟨?_, ?_⟩⟩
    · exact nonplanar_secant_tangent_witness γ hγ hn (γ p.1.1.2)
        (sourceVelocity γ p.1.1.2) hp.2.1
    · exact cross_zero_minor _ _ hp.2.2.1 j c
    · obtain ⟨t, ht⟩ := nonplanar_plane_witness γ hn
        (transverseNormal (γ p.1.2 - γ p.1.1.2) j c)
        (transverseNormal_ne_zero _ j c hj hc)
        (normalValue (transverseNormal (γ p.1.2 - γ p.1.1.2) j c) (γ p.1.1.2))
      rw [transverse_planeEquation] at ht
      exact ⟨t, ht⟩
  apply (dimH_mono hsub).trans
  simp only [dimH_iUnion]
  exact iSup_le (fun j => iSup_le (hS j))



def passiveForgetCollinearRatio : ((W × ℝ) × (Fin 3 → ℝ)) →L[ℝ] (((W × ℝ) × ℝ) × ℝ) where
  toFun p := (((p.1.1, p.2 0), p.2 1), p.1.2)
  map_add' p q := rfl
  map_smul' c p := rfl
  cont := by fun_prop

theorem passive_regular_collinear_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) :
    dimH {p : ((W × ℝ) × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1.2 ∧ γ p.2 ≠ γ p.1.1.2 ∧
      γ p.2 ≠ γ p.1.2 ∧
      crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0 ∧
      secantTangentDet γ (dropPassivePair p.1) ≠ 0} ≤ Module.finrank ℝ (W × ℝ) := by
  let S : Set ((W × ℝ) × (Fin 3 → ℝ)) :=
    {p | collinearResidual γ (dropPassiveLift p) = 0 ∧ p.2 2 ≠ 0 ∧ p.2 2 ≠ 1 ∧
      secantTangentDet γ (p.2 0, p.2 1) ≠ 0}
  have hsub : {p : ((W × ℝ) × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1.2 ∧ γ p.2 ≠ γ p.1.1.2 ∧
      γ p.2 ≠ γ p.1.2 ∧
      crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0 ∧
      secantTangentDet γ (dropPassivePair p.1) ≠ 0} ⊆ passiveForgetCollinearRatio '' S := by
    rintro ⟨⟨⟨w, s⟩, t⟩, u⟩ ⟨hst, hus, hut, hc, hg⟩
    obtain ⟨a, ha⟩ := cross_zero_exists_ratio (γ t - γ s) (γ u - γ s)
      (sub_ne_zero.mpr hst) hc
    have hane0 : a ≠ 0 := by
      intro he
      apply hus
      ext i
      have h := ha i
      simp only [Pi.sub_apply, he, zero_mul] at h
      linarith
    have hane1 : a ≠ 1 := by
      intro he
      apply hut
      ext i
      have h := ha i
      simp only [Pi.sub_apply, he, one_mul] at h
      linarith
    refine ⟨((w, u), ![s, t, a]), ⟨?_, hane0, hane1, hg⟩, rfl⟩
    ext i
    change γ u i - (1 - a) * γ s i - a * γ t i = 0
    have h := ha i
    simp only [Pi.sub_apply] at h
    nlinarith
  exact (dimH_mono hsub).trans (((passiveForgetCollinearRatio (W := W)).lipschitzWith.dimH_image_le S).trans
    (passive_collinear_lift_dimH_le γ hγ))

/-- Distinct collinear triples on a regular nonplanar analytic curve form a
set of Hausdorff dimension at most one. Both regular and critical secants
are covered, including analytic zeros of arbitrary multiplicity. -/
theorem passive_collinear_dimH_le (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hn : ¬ Coplanar ℝ (range γ)) :
    dimH {p : ((W × ℝ) × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1.2 ∧ γ p.2 ≠ γ p.1.1.2 ∧
      γ p.2 ≠ γ p.1.2 ∧ sourceVelocity γ p.1.1.2 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0} ≤ Module.finrank ℝ (W × ℝ) := by
  let C : Set (((W × ℝ) × ℝ) × ℝ) := {p | γ p.1.2 ≠ γ p.1.1.2 ∧
    sourceVelocity γ p.1.1.2 ≠ 0 ∧
    crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0 ∧
    secantTangentDet γ (dropPassivePair p.1) = 0}
  let R : Set (((W × ℝ) × ℝ) × ℝ) := {p | γ p.1.2 ≠ γ p.1.1.2 ∧ γ p.2 ≠ γ p.1.1.2 ∧
    γ p.2 ≠ γ p.1.2 ∧
    crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0 ∧
    secantTangentDet γ (dropPassivePair p.1) ≠ 0}
  have hsub : {p : ((W × ℝ) × ℝ) × ℝ | γ p.1.2 ≠ γ p.1.1.2 ∧ γ p.2 ≠ γ p.1.1.2 ∧
      γ p.2 ≠ γ p.1.2 ∧ sourceVelocity γ p.1.1.2 ≠ 0 ∧
      crossProduct (γ p.1.2 - γ p.1.1.2) (γ p.2 - γ p.1.1.2) = 0} ⊆ C ∪ R := by
    intro p hp
    by_cases h : secantTangentDet γ (dropPassivePair p.1) = 0
    · exact Or.inl ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2, h⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2, h⟩
  apply (dimH_mono hsub).trans
  rw [dimH_union]
  exact max_le (passive_critical_collinear_dimH_le γ hγ hn)
    (passive_regular_collinear_dimH_le γ hγ)


end
end KnotRemanence
