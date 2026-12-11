import TrexagonCompat
import Trefoil.SectionD
import Trefoil.BufferedCubeLabels

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9 Chunk9.Integration PhysicalWall Nondevelopable RegressionHit
open scoped Topology
open private inverted_of_unaligned from PhysicalWallTransition
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

noncomputable def MixedInversion (F : WallData K a t) : Prop :=
  ∃ s∈physicalSites K a t, ∃ r∈physicalSites K a t,
    s<r ∧ F.x r<F.x s ∧ F.color r≠F.color s

theorem mixed_inversion_of_unaligned (F : WallData K a t) (sel : Selected K a t i)
    (free : ¬HasTrefoilHexagon K) (bad : ¬Aligned (source K a t) (axis K a t)) :
    MixedInversion F := by
  have turn := sel.loss.in_source_turn
  have ne := (Cap.distinct_anchor K sel.anchor turn).symm
  obtain ⟨s,r,x,y,al,sr,rt,x0,xy,y1,atR,atS⟩ := alternating_quadrisecant sel.anchor turn
    (inverted_of_unaligned (sub_ne_zero.mpr ne) bad)
  have hs : s∈physicalSites K a t := ⟨⟨al,sr.trans rt⟩,y,⟨x0.trans xy,y1⟩,atS⟩
  have hr : r∈physicalSites K a t := ⟨⟨al.trans sr,rt⟩,x,⟨x0,xy.trans y1⟩,atR⟩
  have rx := chord_parameter_injective ne ((F.hit r hr).symm.trans atR)
  have sy := chord_parameter_injective ne ((F.hit s hs).symm.trans atS)
  have rev : F.x r<F.x s := rx ▸ sy ▸ xy
  exact ⟨s,hs,r,hr,sr,rev,fun same => sr.asymm (F.source_order hr hs same rev free)⟩

theorem nondevelopable_loss_has_mixed_nonsplit_switch (spheres : SplitResolutionSpanningSpheres)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t) (P : F.ProtectedCube), MixedInversion F ∧ ∃ j : Fin P.index.m,
      ¬P.switchStatus j ∧ ¬∃ W : Space ≃ₜ Space, ∃ r>0,
        SeparatedSmoothing W r (P.surgery j (before P.color (P.color j) j)) := by
  obtain ⟨D,_,_⟩ := nondevelopable_data facts
  obtain ⟨F,⟨P⟩⟩ := protected_cube_of_classification kn nh sel facts
  have bad : ¬Aligned (source K a t) (axis K a t) := by
    intro aligned
    exact no_recurring_split_of_spanning spheres D (recurring_of_aligned D sel.anchor sel.exposed
      (facts_goodPlane facts) kn nh sel.loss aligned)
  obtain ⟨j,changes⟩ := P.exists_changing_switch sel.loss
  exact ⟨F,P,mixed_inversion_of_unaligned F sel nh bad,j,changes,fun split =>
    changes (canonical_status_of_one_split spheres P sel.loss.in_source_turn.1 j split)⟩

noncomputable def ResidualNondevelopableLoss (K : AnalyticKnot) : Prop :=
  ∃ a t i : ℝ, Selected K a t i ∧ Facts .nondevelopable K a t i ∧
    ∃ (F : WallData K a t) (P : F.ProtectedCube), MixedInversion F ∧ ∃ j : Fin P.index.m,
      ¬P.switchStatus j ∧ ¬∃ W : Space ≃ₜ Space, ∃ r>0,
        SeparatedSmoothing W r (P.surgery j (before P.color (P.color j) j))

theorem counterexample_has_residual_nondevelopable_loss (B : SplitResolutionSpanningSpheres)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K) : ResidualNondevelopableLoss K := by
  have ordinary (E : CrossingWindow K) : OrdinarySplitComparison E :=
    ordinarySplitComparison_of_spheres (fun C e => (compatible_slice_spheres_iff C e).mpr (B.on_window E C e))
  obtain ⟨a,t,i,D,sel,good,multiple,nd|stat|focus⟩ := selected_cases_with_sectionD ordinary kn nh
  · let facts : Facts .nondevelopable K a t i :=
      ⟨good,multiple,ContactCase.nondevelopable D multiple nd.1 nd.2,rfl⟩
    exact ⟨a,t,i,sel,facts,nondevelopable_loss_has_mixed_nonsplit_switch B kn nh sel facts⟩
  · obtain ⟨δ,pos,exclude⟩ := stationaryCharts_excludesLoss (i:=i) stat.2.2.stationaryCharts
    obtain ⟨E,loc⟩ := sel.loss δ pos
    exact (exclude E loc).elim
  · obtain ⟨G⟩ := focus.2
    exact (no_recurring_split_of_spanning B D
      (G.classified_moving_focus_physical_split D sel.anchor sel.exposed good kn nh sel.loss)).elim

theorem manuscript_of_no_residual_nondevelopable_loss (B : SplitResolutionSpanningSpheres)
    (exclude : ∀ K : AnalyticKnot, ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
      ¬ResidualNondevelopableLoss K) : Manuscript.ManuscriptClaim := by
  apply Manuscript.mainClaim_iff_manuscriptClaim.mp
  intro K kn
  by_contra nh
  exact exclude K kn nh (counterexample_has_residual_nondevelopable_loss B kn nh)

end
end Trefoil.OneHole.Extraction.ProofBlocks
