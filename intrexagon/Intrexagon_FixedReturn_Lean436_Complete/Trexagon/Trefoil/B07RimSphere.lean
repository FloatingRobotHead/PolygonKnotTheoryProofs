import TrexagonCompat
import Trefoil.B07LocalDisk
import Trefoil.B07RimLongitude

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

noncomputable def TameLongitudeLemma : Prop := ∀ P : TubeChart, IsOpenEmbedding P → ExteriorFilling P →
  ∃ C : ℝ × ℂ → Space, IsOpenEmbedding C ∧
    range (fun w : Angle => C (0,w.val))=range (track P 2) ∧
    Disjoint (C '' bandFlatDisk) (tubeInterior P)

theorem span_of_tubed_annulus (dehn : TameLongitudeLemma) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum S (J ∘ coord) A i)
    (a : MarkedAnnulus (J ∘ coord) (fun e => range (A e)))
    (N : AnnulusNeighborhood (range a.map) (fun e => range (A e))) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side V r i e) ∧
      Nonempty (Span (J ∘ coord) V r) := by
  obtain ⟨P,ep,fill,rim,_,interior⟩ := tube_at_rim_of_neighborhood a N i std.split
  obtain ⟨C,ec,edge,clear⟩ := dehn P ep fill
  have covers : range (track P 2) ⊆ C '' bandFlatDisk := by
    rw [←edge]; rintro _ ⟨w,rfl⟩
    exact ⟨(0,w.val),⟨rfl,(mem_sphere_zero_iff_norm.mp w.property).le⟩,rfl⟩
  obtain ⟨inside,apart,_,contact⟩ := exterior_contact_on_band rim interior covers clear
  exact span_of_local_disk J std C ec inside apart (fun z hit => (contact (z,0)).mp hit)

noncomputable def TubedSpanningDiskSupply : Prop :=
  ∀ (J : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (A : Bool → CircleMap) (i : Bool),
    StandardBandSum S (J ∘ coord) A i → RailNeighborhood S J →
    ∃ d : AvoidingDisk S (J ∘ coord),
      Nonempty (AnnulusNeighborhood (range d.map ∪ range (J ∘ coord)) (fun e => range (A e)))

theorem b07_of_tubed_spanning_disks (disks : TubedSpanningDiskSupply)
    (dehn : TameLongitudeLemma) : B07SpanSupply := by
  intro J S A i std rails
  obtain ⟨d,⟨neighborhood⟩⟩ := disks J S A i std rails
  obtain ⟨a,actual⟩ := step_three J std rails d
  exact span_of_tubed_annulus dehn J std a (actual ▸ neighborhood)

theorem manuscript_of_tubed_spanning_disks (disks : TubedSpanningDiskSupply)
    (dehn : TameLongitudeLemma) : Manuscript.ManuscriptClaim :=
  manuscript_of_B07 (b07_of_tubed_spanning_disks disks dehn)

end
end TrexagonTransfer.BandAnnulus
