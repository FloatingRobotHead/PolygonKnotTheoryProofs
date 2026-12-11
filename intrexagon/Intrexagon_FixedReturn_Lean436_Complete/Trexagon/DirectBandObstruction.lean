import TrexagonCompat
import OneCapSeparator
import Trefoil.B07PhysicalConclusion

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
open private bool_flip other_ne from RailBandConstruction
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

noncomputable def railOrder (i : Bool) : Time ≃ₜ Time := if i then Homeomorph.refl _ else unitInterval.symmHomeomorph

theorem span_or_strict_rail_return (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (W : Space ≃ₜ Space) {r : ℝ}
    (rp : 0 < r) (labels : ∀ e, range (A e) ⊆ side W r i e) :
    (∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e) ⊆ side V q i e) ∧ Nonempty (Span (J ∘ coord) V q)) ∨
    ∃ s t : Time, s < t ∧ r < ‖W (J (coord (railOrder i s,0)))‖ ∧ ‖W (J (coord (railOrder i t,0)))‖ < r := by
  let g (t : Time) := W (J (coord (t,0)))
  let R := railOrder i
  let f := g ∘ R
  have eg : IsEmbedding g := W.isEmbedding.comp (std.band_embedded.comp
    ((continuous_id.prodMk continuous_const).isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)).isEmbedding)
  have ef : IsEmbedding f := eg.comp R.isEmbedding
  let L (e) := W '' range (A e)
  have compact (e) : IsCompact (L e) := (isCompact_range (std.circles_embedded e).continuous).image W.continuous
  have inner (x) (hx : x ∈ L i) : ‖x‖ < r := by
    obtain ⟨y,hy,rfl⟩ := hx
    simpa [side] using! labels i hy
  have outer (x) (hx : x ∈ L (!i)) : r < ‖x‖ := by
    obtain ⟨y,hy,rfl⟩ := hx
    simpa [side,other_ne i] using! labels (!i) hy
  have tip (e) : g (face e) ∈ L e := mem_image_of_mem W ((std.short_sides e (face e,0)).mpr rfl)
  have ends : R 0 = face i ∧ R 1 = face (!i) := by cases i <;> simp [R,railOrder,face]
  have start : ‖f 0‖ < r := by change ‖g (R 0)‖ < r; rw [ends.1]; exact inner _ (tip _)
  have finish : r < ‖f 1‖ := by change r < ‖g (R 1)‖; rw [ends.2]; exact outer _ (tip _)
  by_cases ret : ∃ s t : Time, s < t ∧ r < ‖f s‖ ∧ ‖f t‖ < r
  · exact .inr ret
  · left
    obtain ⟨H,c,ih,oh,one⟩ := single_crossing_without_return f ef (compact i) (compact (!i))
      rp inner outer start finish (fun s t st gt lt => ret ⟨s,t,st,gt,lt⟩)
    let Q := W.trans H
    have lab (e) : range (A e) ⊆ side Q r i e := by
      intro x hx
      by_cases ei : e = i
      · subst e
        simpa [side,Q] using! ih _ (mem_image_of_mem W hx)
      · have flip := bool_flip ei
        simpa [side,Q,ei] using! oh _ (mem_image_of_mem W (flip ▸ hx))
    apply span_of_one_rail_hit J std Q lab (R c)
    intro z hz
    let t : Time := ⟨z,hz⟩
    have cut := one (R.symm t)
    change ‖H (g (R (R.symm t)))‖ = r ↔ R.symm t = c at cut
    rw [R.apply_symm_apply] at cut
    exact cut.trans (R.symm_apply_eq.trans Subtype.ext_iff)

noncomputable def ObstructedBand : Prop :=
  ∃ (J : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (A : Bool → CircleMap) (i : Bool),
    StandardBandSum S (J ∘ coord) A i ∧ RailNeighborhood S J ∧
    (∀ (W : Space ≃ₜ Space) (r : ℝ), 0 < r → (∀ e, range (A e) ⊆ side W r i e) →
      ∃ s t : Time, s < t ∧ r < ‖W (J (coord (railOrder i s,0)))‖ ∧ ‖W (J (coord (railOrder i t,0)))‖ < r) ∧
    ∀ δ > (0:ℝ), ∃ (W : Space ≃ₜ Space) (r : ℝ), 0 < r ∧ r < 1 ∧ r < δ ∧
      (∀ x ∈ S ∩ range (A i), ‖W x‖ < r) ∧ (∀ x ∈ range (A (!i)), r < ‖W x‖) ∧
      (∀ t : Time, W (J (t.val,0)) = Planar.pack (t.val-(face i).val) 0) ∧
      (radial (W '' attachingEdge J i) ∩ capObstacles J W (range (A (!i))) r).Nonempty ∧
      ∃ a t b : Time, 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        ‖W (J (coord (face i,a)))‖ = r ∧ r < ‖W (J (coord (face i,t)))‖ ∧ ‖W (J (coord (face i,b)))‖ = r

theorem obstruction_of_manuscript_failure (fail : ¬Manuscript.ManuscriptClaim) : ObstructedBand := by
  have missing : ¬B07SpanSupply := fun supply => fail (manuscript_of_B07 supply)
  unfold B07SpanSupply at missing
  by_contra no
  apply missing
  intro J S A i std rails
  by_contra absent
  apply no
  refine ⟨J,S,A,i,std,rails,?_,?_⟩
  · intro W r rp lab
    exact (span_or_strict_rail_return J std W rp lab).resolve_left absent
  · intro δ pos
    obtain ⟨W,r,rp,r1,rd,ins,out,rail,both⟩ := one_cap_excursion_or_span J std rails pos
    exact ⟨W,r,rp,r1,rd,ins,out,rail,both.resolve_left absent⟩

end
end TrexagonTransfer
