import TrexagonCompat
import Trefoil.LossStatus
import PhysicalEventApproximation
import ManuscriptStatement

namespace Trefoil.OneHole.Extraction

open Set

theorem false_of_loss_and_exclusion {K : AnalyticKnot} {a t i : ℝ}
    (loss : LossAtAllScales K a t i) (exclusion : ExcludesLoss K a t i) : False := by
  obtain ⟨δ, hδ, exclude⟩ := exclusion
  obtain ⟨E, atScale⟩ := loss δ hδ
  exact exclude E atScale

theorem excludesLoss_of_resolved_interior_comparison
    {K : AnalyticKnot} {a t i δ : ℝ} (positive : 0 < δ)
    (compare : ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∃ l ∈ Ioo E.p E.b, ∃ r ∈ Ioo E.b E.q,
        IsUnknot (E.D.family l) ↔ IsUnknot (E.D.family r)) :
    ExcludesLoss K a t i := by
  refine ⟨δ, positive, ?_⟩
  intro E loss
  obtain ⟨l, hl, r, hr, same⟩ := compare E loss
  exact E.after r hr (same.mp (E.before l hl))

theorem excludesLoss_of_resolved_comparison {K : AnalyticKnot} {a t i δ : ℝ} (positive : 0 < δ)
    (compare : ∀ E : Event K, LocalizedLoss K a t i δ E →
      (IsUnknot (E.D.family ((E.p + E.b) / 2)) ↔
        IsUnknot (E.D.family ((E.b + E.q) / 2)))) : ExcludesLoss K a t i := by
  apply excludesLoss_of_resolved_interior_comparison positive
  intro E loss
  have left : E.p < E.b := E.times.2.2.1
  have right : E.b < E.q := E.times.2.2.2.1
  refine ⟨(E.p + E.b) / 2, ?_, (E.b + E.q) / 2, ?_, compare E loss⟩
  · constructor <;> linarith
  · constructor <;> linarith

namespace Chunk9

structure Selected (K : AnalyticKnot) (a t i : ℝ) : Prop where
  anchor : a ∈ Ico (0 : ℝ) 1
  exposed : Exposed K a
  hit : contact K a t
  active : i ∈ physicalSites K a t
  loss : LossAtAllScales K a t i

theorem exists_selected_outside {K : AnalyticKnot} (knotted : ¬ IsUnknot (range K.curve))
    {skip : Set ℝ} (small : skip.Countable) :
    ∃ a t i : ℝ, a ∉ skip ∧ Selected K a t i := by
  obtain ⟨a, ha, avoid, exposed, t, hit, i, active, loss⟩ :=
    original_contact_with_fixed_active_site K knotted skip small
  exact ⟨a, t, i, avoid, ⟨ha, exposed, hit, active, loss⟩⟩

theorem uncountably_many_loss_anchors {K : AnalyticKnot} (knotted : ¬ IsUnknot (range K.curve)) :
    ¬ Set.Countable {a : ℝ | ∃ t i : ℝ, Selected K a t i} := by
  intro small
  obtain ⟨a, t, i, avoid, selected⟩ := exists_selected_outside knotted small
  exact avoid ⟨t, i, selected⟩

inductive Branch where
  | singleSite
  | nondevelopable
  | developableNonfocal
  | movingFocus

abbrev CaseFacts := Branch → AnalyticKnot → ℝ → ℝ → ℝ → Prop

noncomputable def SiteCondition (branch : Branch) (K : AnalyticKnot) (a t i : ℝ) : Prop :=
  match branch with
  | .singleSite => ∀ j ∈ physicalSites K a t, j = i
  | .nondevelopable | .developableNonfocal | .movingFocus =>
      ∃ j ∈ physicalSites K a t, j ≠ i

inductive ContactCase (facts : CaseFacts) (K : AnalyticKnot) (a t i : ℝ) : Type where
  | singleSite : SiteCondition .singleSite K a t i → facts .singleSite K a t i →
      ContactCase facts K a t i
  | nondevelopable : SiteCondition .nondevelopable K a t i → facts .nondevelopable K a t i →
      ContactCase facts K a t i
  | developableNonfocal : SiteCondition .developableNonfocal K a t i →
      facts .developableNonfocal K a t i → ContactCase facts K a t i
  | movingFocus : SiteCondition .movingFocus K a t i → facts .movingFocus K a t i →
      ContactCase facts K a t i

noncomputable def ClassifiedSelection (facts : CaseFacts) : Prop :=
  ∀ K : AnalyticKnot, ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
    ∃ a t i : ℝ, a ∈ Ico (0 : ℝ) 1 ∧ Exposed K a ∧ contact K a t ∧
      i ∈ physicalSites K a t ∧ LossAtAllScales K a t i ∧ Nonempty (ContactCase facts K a t i)

theorem classifiedSelection_of_countable_exceptions {facts : CaseFacts}
    (classify : ∀ K : AnalyticKnot, ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
      ∃ skip : Set ℝ, skip.Countable ∧ ∀ a t i : ℝ, a ∉ skip → Selected K a t i →
        ((∀ j ∈ physicalSites K a t, j = i) → facts .singleSite K a t i) ∧
        ((∃ j ∈ physicalSites K a t, j ≠ i) → facts .nondevelopable K a t i ∨
          facts .developableNonfocal K a t i ∨ facts .movingFocus K a t i)) :
    ClassifiedSelection facts := by
  classical
  intro K knotted noHex
  obtain ⟨skip, small, casesAt⟩ := classify K knotted noHex
  obtain ⟨a, t, i, avoid, selected⟩ := exists_selected_outside knotted small
  obtain ⟨single, multiple⟩ := casesAt a t i avoid selected
  refine ⟨a, t, i, selected.anchor, selected.exposed, selected.hit, selected.active, selected.loss, ?_⟩
  by_cases unique : ∀ j ∈ physicalSites K a t, j = i
  · exact ⟨.singleSite unique (single unique)⟩
  · push_neg at unique
    rcases multiple unique with h | h | h
    · exact ⟨.nondevelopable unique h⟩
    · exact ⟨.developableNonfocal unique h⟩
    · exact ⟨.movingFocus unique h⟩

noncomputable def CaseExclusion (facts : CaseFacts) (branch : Branch) : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ), ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
    Selected K a t i → SiteCondition branch K a t i → facts branch K a t i → ExcludesLoss K a t i

theorem trexagon_main_of_cases {facts : CaseFacts}
    (classify : ClassifiedSelection facts)
    (singleSite : CaseExclusion facts .singleSite)
    (nondevelopable : CaseExclusion facts .nondevelopable)
    (developableNonfocal : CaseExclusion facts .developableNonfocal)
    (movingFocus : CaseExclusion facts .movingFocus) :
    Trefoil.MainClaim := by
  intro K knotted
  by_contra noHex
  obtain ⟨a, t, i, ha, exposed, hit, active, loss, ⟨branch⟩⟩ := classify K knotted noHex
  have selected : Selected K a t i := ⟨ha, exposed, hit, active, loss⟩
  apply false_of_loss_and_exclusion loss
  cases branch with
  | singleSite sites hbranch => exact singleSite K a t i knotted noHex selected sites hbranch
  | nondevelopable sites hbranch => exact nondevelopable K a t i knotted noHex selected sites hbranch
  | developableNonfocal sites hbranch => exact developableNonfocal K a t i knotted noHex selected sites hbranch
  | movingFocus sites hbranch => exact movingFocus K a t i knotted noHex selected sites hbranch

theorem trexagon_manuscript_of_cases {facts : CaseFacts}
    (classify : ClassifiedSelection facts)
    (singleSite : CaseExclusion facts .singleSite)
    (nondevelopable : CaseExclusion facts .nondevelopable)
    (developableNonfocal : CaseExclusion facts .developableNonfocal)
    (movingFocus : CaseExclusion facts .movingFocus) :
    Trefoil.Manuscript.ManuscriptClaim :=
  Trefoil.Manuscript.mainClaim_iff_manuscriptClaim.mp
    (trexagon_main_of_cases classify singleSite nondevelopable developableNonfocal movingFocus)

end Chunk9
end Trefoil.OneHole.Extraction
