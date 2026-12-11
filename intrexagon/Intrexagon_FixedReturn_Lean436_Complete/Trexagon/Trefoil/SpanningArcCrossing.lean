import TrexagonCompat
import Trefoil.PhysicalRailClosure

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private exterior_compact exterior_in_band_smoothing from Trefoil.PhysicalRailClosure
open private railClosure_image from Trefoil.RegularBandSphere

structure SpanningBandIntersection (D : (ℝ × ℂ) ≃ₜ Space) (k r : ℝ) where
  arc : C(Time,Time × Time)
  embedding : Topology.IsEmbedding arc
  start : (arc 0).2=0
  finish : (arc 1).2=1
  interior : ∀ s : Time, s≠0 → s≠1 → (arc s).2.val∈Ioo (0:ℝ) 1
  intersection : sphere 0 r ∩ range (D ∘ chordBand k)=range (D ∘ chordBand k ∘ arc)

theorem SpanningBandIntersection.rail_hits {D : (ℝ × ℂ) ≃ₜ Space} {k r : ℝ}
    (P : SpanningBandIntersection D k r) (nk : k≠0) (z : Time) (e : Bool) :
    D (boundaryRail k e z)∈sphere 0 r ↔ z=(P.arc (if e then 1 else 0)).1 := by
  let endpt : Time := if e then 1 else 0
  have face : (P.arc endpt).2=endpt  := by
    unfold endpt
    cases e
    · exact P.start
    · exact P.finish
  have embed : Function.Injective (D ∘ chordBand k) := D.injective.comp (chordBand_isEmbedding nk).injective
  change (D ∘ chordBand k) (z,endpt)∈sphere 0 r ↔ z=(P.arc endpt).1
  constructor
  · intro hit
    obtain ⟨u,eq⟩ := (P.intersection ▸ (show (D ∘ chordBand k) (z,endpt)∈
      sphere 0 r ∩ range (D ∘ chordBand k) from ⟨hit,mem_range_self _⟩))
    have same := embed eq
    have w := congrArg Prod.snd same
    change (P.arc u).2=endpt at w
    have atEnd : u=endpt := by
      rcases eq_or_ne u 0 with rfl|nonzero
      · cases e
        · rfl
        · exact False.elim (zero_ne_one (P.start.symm.trans w))
      rcases eq_or_ne u 1 with rfl|nonone
      · cases e
        · exact False.elim (one_ne_zero (P.finish.symm.trans w))
        · rfl
      have inner := P.interior u nonzero nonone
      rw [w] at inner
      cases e
      · exact False.elim ((lt_irrefl 0) inner.1)
      · exact False.elim ((lt_irrefl 1) inner.2)
    exact atEnd ▸ (congrArg Prod.fst same).symm
  · rintro rfl
    have hit := (P.intersection.symm ▸ (mem_range_self endpt (f:=D ∘ chordBand k ∘ P.arc)) :
      (D ∘ chordBand k) (P.arc endpt)∈ sphere 0 r ∩ range (D ∘ chordBand k))
    have pair : ((P.arc endpt).1,endpt)=P.arc endpt := Prod.ext rfl face.symm
    rw [pair]; exact hit.1

theorem crossing_on_original_exterior_of_spanning_arc (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space}
    (cs : IsCompact S) (W : Space ≃ₜ Space) {k j r : ℝ} (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (rp : 0<r) (clear : ∀ x∈bandSmoothing (D ∘ chordBand k) S, ‖W x‖≠r)
    (P : SpanningBandIntersection (D.trans W) k r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D p)‖) L ((P.arc 0).1.val,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic S (railClosure D (cylinderExterior D S) j) := by
  let O := cylinderExterior D S
  let c := (P.arc 0).1
  have hits (z : Time) : ‖(D.trans W) (z.val,0)‖=r ↔ z.val=c.val := by
    exact (show ‖(D.trans W) (z.val,0)‖=r ↔ z=c by
      simpa [boundaryRail,chordBand,mem_sphere_zero_iff_norm,c] using! P.rail_hits nk z false).trans Subtype.ext_iff
  have avoid (z : Time) (hz : z=0 ∨ z=1) (u : Time) : ‖(D.trans W) (chordBand k (z,u))‖≠r :=
    clear _ (.inr ⟨(z,u),hz,rfl⟩)
  have cInterior : c.val∈Ioo (0:ℝ) 1 := by
    have off (h : c=0 ∨ c=1) := avoid c h 0
    have notFace : ¬(c=0 ∨ c=1) := by intro eq; exact off eq (by simpa [chordBand] using! (hits c).mpr rfl)
    exact ⟨lt_of_le_of_ne c.property.1 (fun h => notFace (.inl (Subtype.ext h.symm))),
      lt_of_le_of_ne c.property.2 (fun h => notFace (.inr (Subtype.ext h)))⟩
  have iso := isotopic_crossing_of_transverse_rail (D.trans W) O (exterior_compact D cs) nk sk sj lo hi rp cInterior
    hits avoid (fun p hp => ⟨hp.2,clear _ (exterior_in_band_smoothing D S sk ⟨p,hp,rfl⟩)⟩) der trans
  have back (v : ℝ) : W.symm '' railClosure (D.trans W) O v=railClosure D O v := by
    rw [railClosure_image,show (D.trans W).trans W.symm=D from Homeomorph.ext (fun x => W.symm_apply_apply (D x))]
  have move := OneHole.Extraction.CurvedModel.ambient_image W.symm iso
  rw [back,back,railClosure_of_cylinder_trace D S sk trace] at move
  exact move

end
end Trefoil.Tangle
