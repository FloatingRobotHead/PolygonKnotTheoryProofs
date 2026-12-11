import TrexagonCompat
import UpperRailSphere
import Trefoil.PhysicalRailClosure

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private railClosure_image from Trefoil.RegularBandSphere
open private exterior_compact exterior_in_band_smoothing from Trefoil.PhysicalRailClosure

theorem crossing_on_original_exterior_of_upper_rail (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} (cs : IsCompact S)
    (W : Space ≃ₜ Space) {k j r c : ℝ} (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1)
    (clear : ∀ x∈bandSmoothing (D ∘ chordBand k) S, ‖W x‖≠r)
    (core : ∀ z : Time, ‖W (D (bandUpperCoordinates k (z.val,0)))‖=r ↔ z.val=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D (bandUpperCoordinates k p))‖) L (c,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic S (railClosure D (cylinderExterior D S) j) := by
  let O := cylinderExterior D S
  have move := isotopic_crossing_of_transverse_upper_rail (D.trans W) O (exterior_compact D cs)
    nk sk sj lo hi rp hc core (fun z endFace u => clear _ (.inr ⟨(z,u),endFace,rfl⟩))
    (fun p hp => ⟨hp.2,clear _ (exterior_in_band_smoothing D S sk ⟨p,hp,rfl⟩)⟩) der trans
  have back (v : ℝ) : W.symm '' railClosure (D.trans W) O v=railClosure D O v := by
    rw [railClosure_image]
    have eq : (D.trans W).trans W.symm=D := Homeomorph.ext (fun x => W.symm_apply_apply (D x))
    rw [eq]
  have iso := OneHole.Extraction.CurvedModel.ambient_image W.symm move
  rw [back,back,railClosure_of_cylinder_trace D S sk trace] at iso
  exact iso

end
end Trefoil.Tangle
