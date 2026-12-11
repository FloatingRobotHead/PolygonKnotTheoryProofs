import TrexagonCompat
import NondevelopablePrivateCuts
import PhysicalSpectatorSubsets

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric Topology OneHole OneHole.Extraction Tangle SpectatorEdit
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem protected_physical_smoothings {i : ℝ} (hi : i ∈ physicalSites K a d)
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ z : Marks in 𝓝 ((a,i),(i,d)), ∃ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
      ∀ (E : Event K) (M : MarkedCrossingChart E.toCrossingWindow), M.i = i →
        ∀ᶠ s in 𝓝[≠] E.b, ∀ (P : Edits ι) (e : Bool) (H : Space ≃ₜ Space),
          H '' closedArc K z.1.1 z.1.2 = range (M.smoothingCircle s e) →
          H '' closedArc K z.2.1 z.2.2 = range (M.smoothingCircle s (!e)) →
          (∀ j, MapsTo H.symm (ball (P.center j) (P.radius j))
            (cthickening ε (K.curve '' F.later i))) →
          AtSlice M s P → PhysicalConclusion M s P e := by
  obtain ⟨ε,ep,cuts⟩ := F.protected_private_spheres hi knotted free
  refine ⟨ε,ep,cuts.mono ?_⟩
  rintro z ⟨G,cut,sep⟩
  refine ⟨G,cut,?_⟩
  intro E M _active
  filter_upwards [Edits.physical_smoothing_split_after_protected_edits (ι:=ι) M]
    with s useEdits
  intro P e H left right rooms slice
  apply useEdits P e (closedArc K z.1.1 z.1.2) (closedArc K z.2.1 z.2.2)
    ∅ (cthickening ε (K.curve '' F.later i)) H
  · simpa only [union_empty] using! sep
  · exact left
  · exact right
  · exact fun j => Or.inr (rooms j)
  · exact slice.strands
  · exact slice.exhaust
  · exact slice.inactive

theorem protected_physical_subsets {i : ℝ} (hi : i ∈ physicalSites K a d)
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ z : Marks in 𝓝 ((a,i),(i,d)), ∃ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
      ∀ (E : Event K) (M : MarkedCrossingChart E.toCrossingWindow), M.i = i →
        ∀ᶠ s in 𝓝[≠] E.b, ∀ (P : Edits ι) (e : Bool) (H : Space ≃ₜ Space),
          H '' closedArc K z.1.1 z.1.2 = range (M.smoothingCircle s e) →
          H '' closedArc K z.2.1 z.2.2 = range (M.smoothingCircle s (!e)) →
          (∀ j, MapsTo H.symm (ball (P.center j) (P.radius j))
            (cthickening ε (K.curve '' F.later i))) →
          AtSlice M s P → ∀ J : Finset ι, PhysicalConclusion M s (P.select J) e := by
  classical
  obtain ⟨ε,ep,cuts⟩ := F.protected_private_spheres hi knotted free
  refine ⟨ε,ep,cuts.mono ?_⟩
  rintro z ⟨G,cut,sep⟩
  refine ⟨G,cut,?_⟩
  intro E M _active
  have all := Filter.eventually_all.mpr (fun J : Finset ι =>
    Edits.physical_smoothing_split_after_protected_edits (ι:=J) M)
  filter_upwards [all] with s useEdits
  intro P e H left right rooms slice J
  apply useEdits J (P.select J) e (closedArc K z.1.1 z.1.2)
    (closedArc K z.2.1 z.2.2) ∅ (cthickening ε (K.curve '' F.later i)) H
  · simpa only [union_empty] using! sep
  · exact left
  · exact right
  · exact fun j => Or.inr (rooms j.val)
  · exact (slice.select J).strands
  · exact (slice.select J).exhaust
  · exact (slice.select J).inactive

end
end Trefoil.Nondevelopable.WallData
