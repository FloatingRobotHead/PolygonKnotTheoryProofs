import TrexagonCompat
import Trefoil.Chunk9Assembly
import NondevelopableLoss
import StationaryWallComparison

namespace Trefoil.OneHole.Extraction.Chunk9.Integration

open Set

noncomputable def NondevelopableCharts (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ l r : ℝ,
    t - η < l ∧ l < t ∧ t < r ∧ r < t + η ∧
    ∃ (n : ℕ) (c : Fin n → Bool)
      (resolution : (Fin n → Bool) → Set Space),
      AmbientIsotopic (shortcut K a l) (resolution (fun _ => true)) ∧
      AmbientIsotopic (shortcut K a r) (resolution (fun _ => false)) ∧
      ∀ j, Nonempty
        (Nondevelopable.SwitchCollar
          (resolution (Nondevelopable.before c (c j) j))
          (resolution (Nondevelopable.after c (c j) j)))

noncomputable def StationaryCharts (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ l ∈ Ioo (t - η) t, ∃ r ∈ Ioo t (t + η),
    ∃ (n : ℕ) (resolve : (Fin n → Bool) → Set Space)
      (left right accessible : Fin n → Bool),
      AmbientIsotopic (shortcut K a l) (resolve left) ∧
      AmbientIsotopic (shortcut K a r) (resolve right) ∧
      ∀ (j : Fin n) (u v : Fin n → Bool), u j ≠ v j →
        (∀ k, k ≠ j → u k = v k) →
        (∀ k, u k ≠ accessible k → k ≠ j → j.val < k.val) →
        (IsUnknot (resolve u) ↔ IsUnknot (resolve v))

theorem nondevelopableCharts_excludesLoss
    {K : AnalyticKnot} {a t i : ℝ}
    (charts : NondevelopableCharts K a t) : ExcludesLoss K a t i :=
  Nondevelopable.excludes_loss_of_collar_paths K a t i charts

theorem stationaryCharts_excludesLoss
    {K : AnalyticKnot} {a t i : ℝ}
    (charts : StationaryCharts K a t) : ExcludesLoss K a t i := by
  refine ⟨1, one_pos, ?_⟩
  apply StationaryWall.excludes_of_arbitrarily_close_comparisons
  intro η positive
  obtain ⟨l, hl, r, hr, n, resolve, left, right, accessible, L, R, flip⟩ :=
    charts η positive
  exact ⟨l, hl, r, hr,
    StationaryWall.endpoint_comparison resolve left right accessible L R flip⟩

noncomputable def NondevelopableChartSupply (facts : CaseFacts) : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ),
    ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
    Selected K a t i → SiteCondition .nondevelopable K a t i →
    facts .nondevelopable K a t i → NondevelopableCharts K a t

noncomputable def StationaryChartSupply (facts : CaseFacts) : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ),
    ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
    Selected K a t i → SiteCondition .developableNonfocal K a t i →
    facts .developableNonfocal K a t i → StationaryCharts K a t

theorem nondevelopable_caseExclusion_of_charts
    {facts : CaseFacts} (supply : NondevelopableChartSupply facts) :
    CaseExclusion facts .nondevelopable := by
  intro K a t i knotted noHex selected sites branch
  exact nondevelopableCharts_excludesLoss
    (supply K a t i knotted noHex selected sites branch)

theorem developableNonfocal_caseExclusion_of_charts
    {facts : CaseFacts} (supply : StationaryChartSupply facts) :
    CaseExclusion facts .developableNonfocal := by
  intro K a t i knotted noHex selected sites branch
  exact stationaryCharts_excludesLoss
    (supply K a t i knotted noHex selected sites branch)

theorem trexagon_main_of_physical_charts
    {facts : CaseFacts}
    (classify : ClassifiedSelection facts)
    (singleSite : CaseExclusion facts .singleSite)
    (nondevelopable : NondevelopableChartSupply facts)
    (developableNonfocal : StationaryChartSupply facts)
    (movingFocus : CaseExclusion facts .movingFocus) : Trefoil.MainClaim :=
  trexagon_main_of_cases classify singleSite
    (nondevelopable_caseExclusion_of_charts nondevelopable)
    (developableNonfocal_caseExclusion_of_charts developableNonfocal) movingFocus

theorem trexagon_manuscript_of_physical_charts
    {facts : CaseFacts}
    (classify : ClassifiedSelection facts)
    (singleSite : CaseExclusion facts .singleSite)
    (nondevelopable : NondevelopableChartSupply facts)
    (developableNonfocal : StationaryChartSupply facts)
    (movingFocus : CaseExclusion facts .movingFocus) :
    Trefoil.Manuscript.ManuscriptClaim :=
  Trefoil.Manuscript.mainClaim_iff_manuscriptClaim.mp
    (trexagon_main_of_physical_charts classify singleSite
      nondevelopable developableNonfocal movingFocus)

end Trefoil.OneHole.Extraction.Chunk9.Integration
