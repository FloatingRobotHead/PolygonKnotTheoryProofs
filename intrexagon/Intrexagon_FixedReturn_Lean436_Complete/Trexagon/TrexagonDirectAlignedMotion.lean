import TrexagonCompat
import TrexagonDirectAlignedLocalization
import Trefoil.DisplacedContraction

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Filter
open scoped Topology
open private localized_affine from Trefoil.DisplacedContraction
noncomputable section

theorem localize_shift {O obstacle fixed : Set Space} (M : Space)
    (co : IsCompact O) (cc : IsClosed obstacle) (cf : IsClosed fixed)
    (free : Disjoint (O ∩ obstacle) fixed)
    (available : ∀ η > 0, ∃ e ∈ Ioo (0 : ℝ) η,
      Disjoint obstacle (shifted M e '' O)) :
    ∃ J : Space ≃ₜ Space,
      (∀ x ∈ fixed, ∀ᶠ y in 𝓝 x, J y = y) ∧ Disjoint obstacle (J '' O) := by
  apply localize_affine_collision M (fun compact closed apart => localized_affine M compact closed apart)
    _ co cc cf free available
  intro d k small lip
  obtain ⟨H,_,_,value⟩ := small_displacement_motion small lip
  exact ⟨H 1,fun x => by simp [value]⟩

end
end Trefoil.OneHole.Extraction.DirectAligned
