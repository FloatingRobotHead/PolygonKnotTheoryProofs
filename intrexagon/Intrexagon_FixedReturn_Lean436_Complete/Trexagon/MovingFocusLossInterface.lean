import TrexagonCompat
import Trefoil.LossStatus
import PhysicalEventApproximation

namespace Trefoil.OneHole.Extraction
open Set

theorem LossAtAllScales.not_excludesLoss {K : AnalyticKnot} {a t i : ℝ}
    (losses : LossAtAllScales K a t i) : ¬ ExcludesLoss K a t i := by
  rintro ⟨δ,positive,excludes⟩
  obtain ⟨E,loss⟩ := losses δ positive
  exact excludes E loss

theorem excludes_loss_of_local_shortcut_status {K : AnalyticKnot} {a t i r : ℝ}
    (positive : 0 < r)
    (comparison : ∀ s ∈ Ioo (t-r) t, ∀ u ∈ Ioo t (t+r),
      ¬contact K a s → ¬contact K a u →
      (IsUnknot (shortcut K a s) ↔ IsUnknot (shortcut K a u))) :
    ExcludesLoss K a t i := by
  refine ⟨r,positive,?_⟩
  intro E loss
  have before := loss.before E.L ⟨le_rfl,loss.bracket.2.1⟩
  have after := loss.after E.R ⟨loss.bracket.2.2.1,le_rfl⟩
  exact after.2 ((comparison E.L ⟨loss.bracket.1,loss.bracket.2.1⟩
    E.R ⟨loss.bracket.2.2.1,loss.bracket.2.2.2⟩ before.1 after.1).mp before.2)

theorem excludes_loss_of_local_shortcut_isotopy {K : AnalyticKnot} {a t i r : ℝ}
    (positive : 0 < r)
    (comparison : ∀ s ∈ Ioo (t-r) t, ∀ u ∈ Ioo t (t+r),
      ¬contact K a s → ¬contact K a u →
      AmbientIsotopic (shortcut K a s) (shortcut K a u)) :
    ExcludesLoss K a t i := by
  apply excludes_loss_of_local_shortcut_status positive
  intro s hs u hu sourceRegular targetRegular
  have H := comparison s hs u hu sourceRegular targetRegular
  exact ⟨fun unknot => H.symm.trans unknot,fun unknot => H.trans unknot⟩

end Trefoil.OneHole.Extraction
