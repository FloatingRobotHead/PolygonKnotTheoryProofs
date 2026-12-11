import TrexagonCompat
import RegularFinite
import PhysicalEventApproximation

namespace Trefoil.RegularResolution
open Set OneHole OneHole.Extraction

noncomputable section

structure FiniteCharts (A B : Set Space) where
  count : ℕ
  change : Fin count → GraphChange
  exterior : Set Space
  outside : ∀ i, exterior ⊆ cylinderExterior (change i).box
  disjoint : ∀ i j, i ≠ j →
    (change j).before ∪ (change j).after ⊆ cylinderExterior (change i).box
  left : A = exterior ∪ ⋃ i, (change i).before
  right : B = exterior ∪ ⋃ i, (change i).after

theorem FiniteCharts.ambient {A B : Set Space} (D : FiniteCharts A B) :
    AmbientIsotopicFixing D.exterior A B := by
  have h := finite_graph_changes Finset.univ D.change D.exterior
    (fun i _ => D.outside i) (fun i _ j _ ne => D.disjoint i j ne)
  simpa only [Finset.mem_univ,iUnion_true,←D.left,←D.right] using! h

theorem FiniteCharts.unknot_iff {A B : Set Space} (D : FiniteCharts A B) :
    IsUnknot A ↔ IsUnknot B :=
  ⟨fun h => D.ambient.forget.symm.trans h,fun h => D.ambient.forget.trans h⟩

theorem regular_no_localized_loss_of_finite_charts
    {K : AnalyticKnot} {a t i : ℝ}
    (charts : ∀ η : ℝ, 0 < η → ∃ l ∈ Ioo (t-η) t, ∃ r ∈ Ioo t (t+η),
      Nonempty (FiniteCharts (shortcut K a l) (shortcut K a r))) :
    ∀ ε : ℝ, ∀ E : Event K, ¬LocalizedLoss K a t i ε E := by
  intro ε E loss
  let η := min (t-E.L) (E.R-t)
  have positive : 0 < η := lt_min
    (sub_pos.mpr loss.bracket.2.1) (sub_pos.mpr loss.bracket.2.2.1)
  obtain ⟨l,hl,r,hr,⟨D⟩⟩ := charts η positive
  have left : E.L ≤ l := by
    linarith [hl.1,show η ≤ t-E.L from min_le_left ..]
  have right : r ≤ E.R := by
    linarith [hr.2,show η ≤ E.R-t from min_le_right ..]
  exact (loss.after r ⟨hr.1,right⟩).2
    (D.unknot_iff.mp (loss.before l ⟨left,hl.2⟩).2)

theorem regular_excludes_loss_of_finite_charts
    {K : AnalyticKnot} {a t i : ℝ}
    (charts : ∀ η : ℝ, 0 < η → ∃ l ∈ Ioo (t-η) t, ∃ r ∈ Ioo t (t+η),
      Nonempty (FiniteCharts (shortcut K a l) (shortcut K a r))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Event K, ¬LocalizedLoss K a t i δ E :=
  ⟨1,zero_lt_one,regular_no_localized_loss_of_finite_charts charts 1⟩

end
end Trefoil.RegularResolution
