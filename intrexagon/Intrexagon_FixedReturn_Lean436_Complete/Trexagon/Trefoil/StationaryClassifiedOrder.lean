import TrexagonCompat
import Trefoil.StationaryApexInversion
import StationaryAffineFrames
import RegularDevelopableAffine
import TrexagonProofBlocks
import Trefoil.ClassifiedPhysicalCube

namespace Trefoil.Cone
open Set PhysicalWall OneHole.Extraction
open private inverted_of_unaligned from PhysicalWallTransition
noncomputable section

structure StationaryInteriorSiteModel (K : AnalyticKnot) (a t c : ℝ) where
  endLevel : ℝ
  p : ℝ
  apexLevel : p ∈ Ioo 0 endLevel
  apexTime : c ∈ Ioo a t
  anchor : LateralHit K a 0 p
  terminal : LateralHit K t endLevel p
  apex : ApexHit K c p
  ordinary : ∀ s x, s ∈ Ioo a t → x ∈ Ioo 0 endLevel → x ≠ p →
    K.curve s=toSpace (x,0,0) → Nonempty (LateralHit K s x p)

private theorem StationaryInteriorSiteModel.side {K : AnalyticKnot} {a t c : ℝ}
    (D : StationaryInteriorSiteModel K a t c) (span : t<a+1) (free : ¬HasTrefoilHexagon K)
    {s x : ℝ} (hs : s∈Ioo a t) (hx : x∈Ioo 0 D.endLevel) (atX : K.curve s=toSpace (x,0,0)) :
    (s<c → x<D.p) ∧ (c<s → D.p<x) ∧ (s=c → x=D.p) := by
  have samePoint (eq : x=D.p) : K.curve s=K.curve c := atX.trans (eq ▸ D.apex.at_rail.symm)
  refine ⟨?_,?_,?_⟩
  · intro before
    rcases lt_trichotomy x D.p with low|eq|high
    · exact low
    · exact (curve_distinct_short K before (by linarith [D.apexTime.2,hs.1]) (samePoint eq).symm).elim
    · obtain ⟨L⟩ := D.ordinary s x hs hx high.ne' atX
      exact (free (stationary_interior_inversion_lower_any D.apexLevel.1 high hx.2
        hs.1 before D.apexTime.2 span D.anchor L D.apex D.terminal)).elim
  · intro after
    rcases lt_trichotomy x D.p with low|eq|high
    · obtain ⟨L⟩ := D.ordinary s x hs hx low.ne atX
      exact (free (stationary_interior_inversion_any hx.1 low D.apexLevel.2
        D.apexTime.1 after hs.2 span D.anchor D.apex L D.terminal)).elim
    · exact (curve_distinct_short K after (by linarith [D.apexTime.1,hs.2]) (samePoint eq)).elim
    · exact high
  · rintro rfl
    exact congrArg (fun q : Space => q 0) (atX.symm.trans D.apex.at_rail)

theorem StationaryInteriorSiteModel.aligned {K : AnalyticKnot} {a t c : ℝ}
    (D : StationaryInteriorSiteModel K a t c) (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1))
    (free : ¬HasTrefoilHexagon K) : Aligned (source K a t) (axis K a t) := by
  by_contra bad
  obtain ⟨s,r,x,y,as',sr,rt,x0,xy,y1,hitR,hitS⟩ := alternating_quadrisecant ha ht
    (inverted_of_unaligned (sub_ne_zero.mpr (Cap.distinct_anchor K ha ht).symm) bad)
  have dpos := D.apexLevel.1.trans D.apexLevel.2
  have coord (v : ℝ) : edge (K.curve a) (K.curve t) v=toSpace (v*D.endLevel,0,0) := by
    rw [D.anchor.at_rail,D.terminal.at_rail]
    ext j
    fin_cases j <;> simp [edge,toSpace,PiLp.add_apply,PiLp.smul_apply]
  let X := x*D.endLevel
  let Y := y*D.endLevel
  have bounds : 0<X ∧ X<Y ∧ Y<D.endLevel := ⟨mul_pos x0 dpos,mul_lt_mul_of_pos_right xy dpos,
    by dsimp [Y]; nlinarith [mul_pos (sub_pos.mpr y1) dpos]⟩
  have atR := hitR.trans (coord x)
  have atS := hitS.trans (coord y)
  have srSide := D.side ht.2 free ⟨as',sr.trans rt⟩ ⟨bounds.1.trans bounds.2.1,bounds.2.2⟩ atS
  have rrSide := D.side ht.2 free ⟨as'.trans sr,rt⟩ ⟨bounds.1,bounds.2.1.trans bounds.2.2⟩ atR
  rcases lt_trichotomy r c with low|same|high
  · have yp : Y<D.p := srSide.1 (sr.trans low)
    obtain ⟨B⟩ := D.ordinary r X ⟨as'.trans sr,rt⟩ ⟨bounds.1,bounds.2.1.trans bounds.2.2⟩
      (bounds.2.1.trans yp).ne atR
    obtain ⟨C⟩ := D.ordinary s Y ⟨as',sr.trans rt⟩ ⟨bounds.1.trans bounds.2.1,bounds.2.2⟩ yp.ne atS
    exact free (stationary_endpoint_inversion bounds.1 bounds.2.1 yp as' sr low (D.apexTime.2.trans ht.2)
      D.anchor C B D.apex)
  · have xp : X=D.p := rrSide.2.2 same
    have yp : Y<D.p := srSide.1 (sr.trans_eq same)
    linarith [bounds.2.1]
  · have px : D.p<X := rrSide.2.1 high
    have cs : c<s := by
      rcases lt_trichotomy s c with l|e|g
      · have b : Y<D.p := srSide.1 l
        linarith [bounds.2.1]
      · have b : Y=D.p := srSide.2.2 e
        linarith [bounds.2.1]
      · exact g
    obtain ⟨B⟩ := D.ordinary r X ⟨as'.trans sr,rt⟩ ⟨bounds.1,bounds.2.1.trans bounds.2.2⟩ px.ne' atR
    obtain ⟨C⟩ := D.ordinary s Y ⟨as',sr.trans rt⟩ ⟨bounds.1.trans bounds.2.1,bounds.2.2⟩
      (px.trans bounds.2.1).ne' atS
    exact free (stationary_initial_endpoint_inversion px bounds.2.1 bounds.2.2 cs sr rt
      (by linarith [D.apexTime.1,ht.2]) D.apex C B D.terminal)

end
end Trefoil.Cone

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set PhysicalWall Cone Chunk9
noncomputable section

noncomputable def StationarySiteModels (K : AnalyticKnot) (a t : ℝ) : Prop :=
  (∃ F : Space ≃ᵃ[ℝ] Space, Nonempty (StationaryEndpointGeometry (affineKnot K F) a t)) ∨
  (∃ (F : Space ≃ᵃ[ℝ] Space) (c : ℝ), Nonempty (StationaryInteriorSiteModel (affineKnot K F) a t c)) ∨
  ∃ (F : Space ≃ᵃ[ℝ] Space) (A B C : ℝ), Nonempty (RegularDevelopableGeometry (affineKnot K F) a t A B C)

theorem stationary_order_or_trefoil_of_models {K : AnalyticKnot} {a t i : ℝ}
    (selected : Selected K a t i) (models : StationarySiteModels K a t) :
    Aligned (source K a t) (axis K a t) ∨ HasTrefoilHexagon K := by
  by_cases hex : HasTrefoilHexagon K
  · exact .inr hex
  left
  rcases models with ⟨F,⟨D⟩⟩ | ⟨F,c,⟨D⟩⟩ | ⟨F,A,B,C,⟨D⟩⟩
  · exact D.aligned_original selected.anchor selected.loss.in_source_turn hex
  · exact (aligned_affineKnot_iff K F a t).mp (D.aligned selected.anchor selected.loss.in_source_turn
      (fun h => hex ((hasTrefoilHexagon_affine_iff K F).mp h)))
  · obtain ⟨E,loc⟩ := selected.loss 1 one_pos
    exact (D.excludes_localized_loss_original F selected.anchor selected.loss.in_source_turn selected.exposed i 1 E loc).elim

end
end Trefoil.OneHole.Extraction.ProofBlocks
