import TrexagonCompat
import Trefoil.ClassifiedNondevelopable
import NondevelopablePhysicalComparison

namespace Trefoil.OneHole.Extraction

open Set Nondevelopable
noncomputable section

theorem LossAtAllScales.in_source_turn
    {K : AnalyticKnot} {a t i : ℝ} (loss : LossAtAllScales K a t i) :
    t∈Ioo a (a+1) := by
  obtain ⟨E,atScale⟩ := loss 1 one_pos
  obtain ⟨aL,_,_,_,_,Ra⟩ := E.times
  have anchor : E.a=a := atScale.anchor
  rw [anchor] at aL Ra
  exact ⟨aL.trans atScale.bracket.2.1,atScale.bracket.2.2.1.trans Ra⟩

theorem ContactRuling.nondevelopable_physical_resolution_cube
    {K : AnalyticKnot} {a t i : ℝ} (data : ContactRuling K a t)
    (ha : a∈Ico (0:ℝ) 1) (loss : LossAtAllScales K a t i)
    (rank : rulingDet K data.tracking.endpoint a≠0) :
    ∃ (F : WallData K a t) (n : ℕ) (site : Fin n → ℝ)
        (resolution : (Fin n → Bool) → Set Space) (δ : ℝ),
      F.U=deriv K.curve a ∧
      F.W=deriv data.tracking.endpoint a • deriv K.curve t-deriv K.curve a ∧
      range site=physicalSites K a t ∧ StrictMono (F.x ∘ site) ∧ 0<δ ∧
      ∀ h : ℝ, |h|<δ → h≠0 →
        AmbientIsotopic (shortcut K a (t+h))
          (resolution (fun _ => decide (0<h))) := by
  have turn := loss.in_source_turn
  obtain ⟨F,hU,hW⟩ := data.nondevelopable_wallData ha turn.2 rank
  obtain ⟨n,site,resolution,δ,cover,ordered,positive,compare⟩ :=
    F.physical_resolution_cube turn.1
  exact ⟨F,n,site,resolution,δ,hU,hW,cover,ordered,positive,compare⟩

theorem ContactRuling.nondevelopable_arbitrarily_close_corners
    {K : AnalyticKnot} {a t i : ℝ} (data : ContactRuling K a t)
    (ha : a∈Ico (0:ℝ) 1) (loss : LossAtAllScales K a t i)
    (rank : rulingDet K data.tracking.endpoint a≠0) :
    ∃ (F : WallData K a t) (n : ℕ) (site : Fin n → ℝ)
        (resolution : (Fin n → Bool) → Set Space),
      range site=physicalSites K a t ∧ StrictMono (F.x ∘ site) ∧
      ∀ η : ℝ, 0<η → ∃ l r : ℝ,
        t-η<l ∧ l<t ∧ t<r ∧ r<t+η ∧
        AmbientIsotopic (shortcut K a l) (resolution (fun _ => false)) ∧
        AmbientIsotopic (shortcut K a r) (resolution (fun _ => true)) := by
  have turn := loss.in_source_turn
  obtain ⟨F,_,_⟩ := data.nondevelopable_wallData ha turn.2 rank
  obtain ⟨n,site,resolution,cover,ordered,compare⟩ :=
    F.arbitrarily_close_physical_corners turn.1
  exact ⟨F,n,site,resolution,cover,ordered,compare⟩

end
end Trefoil.OneHole.Extraction
