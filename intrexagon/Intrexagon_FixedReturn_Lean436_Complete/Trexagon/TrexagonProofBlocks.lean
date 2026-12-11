import TrexagonCompat
import Trefoil.SingleSiteExclusion
import Trefoil.Chunk9Integration

namespace Trefoil.OneHole.Extraction.ProofBlocks

open Set Chunk9 Chunk9.Integration

noncomputable def branchOf {K : AnalyticKnot} {a t i : ℝ}
    (c : Extraction.ContactCase K a t i) : Branch :=
  match c with
  | .single _ _ => .singleSite
  | .nondevelopable _ _ _ _ => .nondevelopable
  | .developableWithoutMovingFocus _ _ _ _ => .developableNonfocal
  | .developableWithMovingFocus _ _ _ _ => .movingFocus

noncomputable def Facts (b : Branch) (K : AnalyticKnot) (a t i : ℝ) : Prop :=
  GoodPlaneAnchor K a ∧
    (∃ j ∈ physicalSites K a t, j ≠ i) ∧
    ∃ c : Extraction.ContactCase K a t i, branchOf c = b

theorem facts_goodPlane {b : Branch} {K : AnalyticKnot} {a t i : ℝ}
    (h : Facts b K a t i) : GoodPlaneAnchor K a := h.1

theorem facts_multiple {b : Branch} {K : AnalyticKnot} {a t i : ℝ}
    (h : Facts b K a t i) : ∃ j ∈ physicalSites K a t, j ≠ i := h.2.1

theorem nondevelopable_data {K : AnalyticKnot} {a t i : ℝ}
    (h : Facts .nondevelopable K a t i) :
    ∃ data : ContactRuling K a t,
      rulingDet K data.tracking.endpoint a ≠ 0 ∧
      ∀ x, ¬ FocalCoordinate K data.tracking.endpoint a x := by
  obtain ⟨c, tag⟩ := h.2.2
  cases c with
  | single data only => cases tag
  | nondevelopable data sites rank regular => exact ⟨data, rank, regular⟩
  | developableWithoutMovingFocus data sites rank vertices => cases tag
  | developableWithMovingFocus data sites rank focus => cases tag

theorem stationary_data {K : AnalyticKnot} {a t i : ℝ}
    (h : Facts .developableNonfocal K a t i) :
    ∃ data : ContactRuling K a t,
      rulingDet K data.tracking.endpoint a = 0 ∧ FixedFocalHits data.tracking := by
  obtain ⟨c, tag⟩ := h.2.2
  cases c with
  | single data only => cases tag
  | nondevelopable data sites rank regular => cases tag
  | developableWithoutMovingFocus data sites rank vertices => exact ⟨data, rank, vertices⟩
  | developableWithMovingFocus data sites rank focus => cases tag

theorem movingFocus_data {K : AnalyticKnot} {a t i : ℝ}
    (h : Facts .movingFocus K a t i) :
    ∃ data : ContactRuling K a t,
      rulingDet K data.tracking.endpoint a = 0 ∧ Nonempty (RegressionHit data.tracking) := by
  obtain ⟨c, tag⟩ := h.2.2
  cases c with
  | single data only => cases tag
  | nondevelopable data sites rank regular => cases tag
  | developableWithoutMovingFocus data sites rank vertices => cases tag
  | developableWithMovingFocus data sites rank focus => exact ⟨data, rank, ⟨focus⟩⟩

theorem classifiedSelection : ClassifiedSelection Facts := by
  intro K knotted noHex
  obtain ⟨a, t, i, ha, exposed, good, hit, active, loss, ⟨c⟩, multiple⟩ :=
    classified_multiple_loss_of_counterexample K knotted noHex
  refine ⟨a, t, i, ha, exposed, hit, active, loss, ?_⟩
  cases c with
  | single data only =>
      obtain ⟨j, hj, different⟩ := multiple
      exact (different (only j hj)).elim
  | nondevelopable data sites rank regular =>
      exact ⟨.nondevelopable sites
        ⟨good, multiple, .nondevelopable data sites rank regular, rfl⟩⟩
  | developableWithoutMovingFocus data sites rank vertices =>
      exact ⟨.developableNonfocal sites
        ⟨good, multiple, .developableWithoutMovingFocus data sites rank vertices, rfl⟩⟩
  | developableWithMovingFocus data sites rank focus =>
      exact ⟨.movingFocus sites
        ⟨good, multiple, .developableWithMovingFocus data sites rank focus, rfl⟩⟩

theorem singleSite_exclusion : CaseExclusion Facts .singleSite := by
  intro K a t i _ _ _ single h
  obtain ⟨j, hj, different⟩ := facts_multiple h
  exact (different (single j hj)).elim

noncomputable def NondevelopableStatusPaths (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ l r : ℝ,
    t - η < l ∧ l < t ∧ t < r ∧ r < t + η ∧
    ∃ (n : ℕ) (c : Fin n → Bool)
      (resolution : (Fin n → Bool) → Set Space),
      AmbientIsotopic (shortcut K a l) (resolution (fun _ => true)) ∧
      AmbientIsotopic (shortcut K a r) (resolution (fun _ => false)) ∧
      ∀ j, IsUnknot (resolution (Nondevelopable.before c (c j) j)) ↔
        IsUnknot (resolution (Nondevelopable.after c (c j) j))

noncomputable def NondevelopableStatusSupply : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ),
    ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
    Selected K a t i → SiteCondition .nondevelopable K a t i →
    Facts .nondevelopable K a t i → NondevelopableStatusPaths K a t

theorem nondevelopableStatusPaths_excludesLoss
    {K : AnalyticKnot} {a t i : ℝ}
    (paths : NondevelopableStatusPaths K a t) : ExcludesLoss K a t i :=
  Nondevelopable.excludes_loss_of_status_paths K a t i paths

theorem nondevelopable_exclusion (supply : NondevelopableStatusSupply) :
    CaseExclusion Facts .nondevelopable := by
  intro K a t i knotted noHex selected sites facts
  exact nondevelopableStatusPaths_excludesLoss
    (supply K a t i knotted noHex selected sites facts)

theorem stationary_exclusion (supply : StationaryChartSupply Facts) :
    CaseExclusion Facts .developableNonfocal :=
  developableNonfocal_caseExclusion_of_charts supply

structure NondevelopablePacket (K : AnalyticKnot) (a t η : ℝ) where
  leftTime : ℝ
  rightTime : ℝ
  leftNear : t - η < leftTime
  leftBefore : leftTime < t
  rightAfter : t < rightTime
  rightNear : rightTime < t + η
  count : ℕ
  color : Fin count → Bool
  resolution : (Fin count → Bool) → Set Space
  leftIdentification : AmbientIsotopic (shortcut K a leftTime) (resolution (fun _ => true))
  rightIdentification : AmbientIsotopic (shortcut K a rightTime) (resolution (fun _ => false))
  switchStatus : ∀ j, IsUnknot (resolution (Nondevelopable.before color (color j) j)) ↔
    IsUnknot (resolution (Nondevelopable.after color (color j) j))

theorem nondevelopablePaths_of_packets {K : AnalyticKnot} {a t : ℝ}
    (packets : ∀ η > 0, Nonempty (NondevelopablePacket K a t η)) :
    NondevelopableStatusPaths K a t := by
  intro η positive
  obtain ⟨p⟩ := packets η positive
  exact ⟨p.leftTime, p.rightTime, p.leftNear, p.leftBefore, p.rightAfter, p.rightNear,
    p.count, p.color, p.resolution, p.leftIdentification, p.rightIdentification, p.switchStatus⟩

structure StationaryPacket (K : AnalyticKnot) (a t η : ℝ) where
  leftTime : ℝ
  rightTime : ℝ
  leftNear : leftTime ∈ Ioo (t - η) t
  rightNear : rightTime ∈ Ioo t (t + η)
  count : ℕ
  resolution : (Fin count → Bool) → Set Space
  leftCorner : Fin count → Bool
  rightCorner : Fin count → Bool
  accessible : Fin count → Bool
  leftIdentification : AmbientIsotopic (shortcut K a leftTime) (resolution leftCorner)
  rightIdentification : AmbientIsotopic (shortcut K a rightTime) (resolution rightCorner)
  switchStatus : ∀ (j : Fin count) (u v : Fin count → Bool), u j ≠ v j →
    (∀ k, k ≠ j → u k = v k) →
    (∀ k, u k ≠ accessible k → k ≠ j → j.val < k.val) →
    (IsUnknot (resolution u) ↔ IsUnknot (resolution v))

theorem stationaryCharts_of_packets {K : AnalyticKnot} {a t : ℝ}
    (packets : ∀ η > 0, Nonempty (StationaryPacket K a t η)) :
    StationaryCharts K a t := by
  intro η positive
  obtain ⟨p⟩ := packets η positive
  exact ⟨p.leftTime, p.leftNear, p.rightTime, p.rightNear, p.count, p.resolution,
    p.leftCorner, p.rightCorner, p.accessible, p.leftIdentification,
    p.rightIdentification, p.switchStatus⟩

structure EventComparison {K : AnalyticKnot} (E : Event K) where
  leftTime : ℝ
  rightTime : ℝ
  leftInterior : leftTime ∈ Ioo E.p E.b
  rightInterior : rightTime ∈ Ioo E.b E.q
  sameStatus : IsUnknot (E.D.family leftTime) ↔ IsUnknot (E.D.family rightTime)

theorem excludesLoss_of_eventComparisons {K : AnalyticKnot} {a t i δ : ℝ}
    (positive : 0 < δ)
    (packets : ∀ E : Event K, LocalizedLoss K a t i δ E → Nonempty (EventComparison E)) :
    ExcludesLoss K a t i := by
  apply excludesLoss_of_resolved_interior_comparison positive
  intro E loss
  obtain ⟨p⟩ := packets E loss
  exact ⟨p.leftTime, p.leftInterior, p.rightTime, p.rightInterior, p.sameStatus⟩

noncomputable def MovingFocusComparisonSupply : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ),
    ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
    Selected K a t i → SiteCondition .movingFocus K a t i →
    Facts .movingFocus K a t i →
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E → Nonempty (EventComparison E)

theorem movingFocus_exclusion (supply : MovingFocusComparisonSupply) :
    CaseExclusion Facts .movingFocus := by
  intro K a t i knotted noHex selected sites facts
  obtain ⟨δ, positive, packets⟩ := supply K a t i knotted noHex selected sites facts
  exact excludesLoss_of_eventComparisons positive packets

theorem main_of_three_supplies
    (nondevelopable : NondevelopableStatusSupply)
    (stationary : StationaryChartSupply Facts)
    (movingFocus : CaseExclusion Facts .movingFocus) : Trefoil.MainClaim :=
  trexagon_main_of_cases classifiedSelection singleSite_exclusion
    (nondevelopable_exclusion nondevelopable) (stationary_exclusion stationary) movingFocus

theorem manuscript_of_three_supplies
    (nondevelopable : NondevelopableStatusSupply)
    (stationary : StationaryChartSupply Facts)
    (movingFocus : CaseExclusion Facts .movingFocus) :
    Trefoil.Manuscript.ManuscriptClaim :=
  Trefoil.Manuscript.mainClaim_iff_manuscriptClaim.mp
    (main_of_three_supplies nondevelopable stationary movingFocus)

theorem manuscript_of_three_comparison_supplies
    (nondevelopable : NondevelopableStatusSupply)
    (stationary : StationaryChartSupply Facts)
    (movingFocus : MovingFocusComparisonSupply) :
    Trefoil.Manuscript.ManuscriptClaim :=
  manuscript_of_three_supplies nondevelopable stationary (movingFocus_exclusion movingFocus)

end Trefoil.OneHole.Extraction.ProofBlocks
