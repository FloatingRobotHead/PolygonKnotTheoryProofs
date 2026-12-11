import TrexagonCompat
import NondevelopableSites
import NondevelopablePath

namespace Trefoil.Nondevelopable.WallData
open Set OneHole OneHole.Extraction
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem canonical_displaced_sites {n : ℕ} (site : Fin n → ℝ)
    (covers : range site = physicalSites K a d)
    (ordered : StrictMono (F.x ∘ site)) (i : Fin n) :
    site '' {j | before (F.color ∘ site) (F.color (site i)) i j ≠ F.color (site i)} =
      F.later (site i) := by
  ext p
  constructor
  · rintro ⟨j,displaced,rfl⟩
    obtain ⟨color,late⟩ := (displaced_iff (F.color ∘ site) (F.color (site i)) i j).mp displaced
    refine ⟨?_,color,ordered late⟩
    rw [←covers]
    exact mem_range_self j
  · rintro ⟨inside,color,late⟩
    rw [←covers] at inside
    obtain ⟨j,rfl⟩ := inside
    refine ⟨j,?_,rfl⟩
    apply (displaced_iff (F.color ∘ site) (F.color (site i)) i j).mpr
    refine ⟨color,?_⟩
    by_contra bad
    exact not_lt_of_ge (ordered.monotone (le_of_not_gt bad)) late

theorem allowed_displaced_sites_subset {n : ℕ} (site : Fin n → ℝ)
    (covers : range site = physicalSites K a d)
    (ordered : StrictMono (F.x ∘ site)) (i : Fin n) (s : Bool)
    (active : F.color (site i) = s) (u : Fin n → Bool)
    (allowed : ∀ j, u j ≠ s → F.color (site j) = s ∧ i.val < j.val) :
    site '' {j | u j ≠ s} ⊆ F.later (site i) := by
  rintro p ⟨j,displaced,rfl⟩
  obtain ⟨color,late⟩ := allowed j displaced
  refine ⟨?_,color.trans active.symm,ordered late⟩
  rw [←covers]
  exact mem_range_self j

end
end Trefoil.Nondevelopable.WallData
