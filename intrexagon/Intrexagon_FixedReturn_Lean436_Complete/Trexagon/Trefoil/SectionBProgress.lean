import TrexagonCompat
import Trefoil.InsetMaterialCoordinates
import Trefoil.TiltedBandSphere

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology
open scoped Topology
noncomputable section

noncomputable def RailNeighborhood (S : Set Space) (J : (ℝ × ℂ) ≃ₜ Space) : Prop :=
  ∃ U : Set (ℝ × ℂ), IsOpen U ∧ (∀ q, coord q∈U) ∧ ∀ p∈U, J p∈S ↔ p.2=0 ∨ p.2=1

noncomputable def StandardRegularSpan : Prop :=
  ∀ (J : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (A : Bool → CircleMap) (inside : Bool),
    StandardBandSum S (J ∘ coord) A inside → RailNeighborhood S J →
    ∃ (W : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side W r inside e) ∧
      ∃ P : Span (J ∘ coord) W r, ∃ L : (ℝ × ℂ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun p => ‖W (J p)‖) L ((P.arc 0).1.val,0) ∧ L≠0

noncomputable def Span.to_physical {D : (ℝ × ℂ) ≃ₜ Space} {k r : ℝ} {W : Space ≃ₜ Space}
    (P : Span (D ∘ chordBand k) W r) : SpanningBandIntersection (D.trans W) k r := by
  refine ⟨P.arc,P.embedding,P.start,P.finish,P.interior,?_⟩
  ext x
  constructor
  · rintro ⟨hit,p,rfl⟩
    obtain ⟨u,hu⟩ := (P.hit p).1 hit
    exact ⟨u,congrArg ((D.trans W) ∘ chordBand k) hu⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(P.hit _).2 (mem_range_self u),_,rfl⟩

theorem actual_material_neighborhood {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, ∃ hk : C.height s≠0, ∀ d : Time, 0<d → ∀ sm : d.val<1/2,
      RailNeighborhood (E.D.family s) ((material _ hk d sm).trans (C.box s)) := by
  filter_upwards [C.standard_band_away_from_corners] with s setup
  obtain ⟨hk,V,op,_,good,rails⟩ := setup
  refine ⟨hk,?_⟩
  intro d hd sm
  let A := axial d.val (far d).val (ordered sm)
  refine ⟨A ⁻¹' V,op.preimage A.continuous,?_,fun p hp => rails (A p) hp⟩
  intro q
  apply (good (core d sm q)).2
  obtain ⟨l,r⟩ := inset_bounds d (far d) (ordered sm) q.1
  exact .inl ⟨(lt_of_lt_of_le hd l).ne',(lt_of_le_of_lt r
    (show far d<1 by change 1-d.val<1; linarith [show 0<d.val from hd])).ne⟩

end
end Trefoil.Tangle.BandTrim

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Tangle.BandTrim
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

theorem compatible_of_standard_regular_span {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (inside : Bool) (make : StandardRegularSpan) : CompatibleSliceSpheres C inside := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.prescribed_band_reduction,actual_material_neighborhood C,C.common_oriented_surgery,
    (small.and C.original_exterior_near).filter_mono nhdsWithin_le_nhds] with s input collar common basic
  intro unk _ emb surgery sep
  obtain ⟨R⟩ := input inside unk sep
  obtain ⟨hk,near⟩ := collar
  let D := C.box s
  let k := C.height s
  let T := core R.d R.small
  let J := (material k hk R.d R.small).trans D
  obtain ⟨W,r,sides,P,L,der,nz⟩ := make J _ R.link inside R.standard (near R.d R.pos R.small)
  obtain ⟨V,Q,labels,arc,germ⟩ := R.lift_span W r sides P
  let p := P.arc 0
  obtain ⟨L',mat,mnz⟩ := material_regular_level hk (fun v => ‖W (D v)‖) p der nz
  have atQ : (Q.arc 0).1.val=(T p).1.val := congrArg (fun v : Time × Time => v.1.val) (arc 0)
  have rail : (D ∘ chordBand k) (Q.arc 0)=D ((Q.arc 0).1.val,0) := by
    change D ((Q.arc 0).1.val,((Q.arc 0).2.val:ℂ)*crossingStrand k (Q.arc 0).1)=_
    rw [Q.start]; simp
  rw [rail] at germ
  have unchanged := D.continuous.continuousAt.eventually germ
  rw [←atQ] at mat
  have regular : HasStrictFDerivAt (fun z => ‖V (D z)‖) L' ((Q.arc 0).1.val,0) :=
    mat.congr_of_eventuallyEq (unchanged.mono (fun z eq => congrArg norm eq.symm))
  have tip (e : Bool) : D ((MarkedCrossingChart.face e).val,0)∈range (C.smoothingCircle s e) := by
    simpa [D,chordBand] using! ((common k basic.1).2.2 e (MarkedCrossingChart.face e,0)).2 rfl
  have inn (x : Space) (hx : x∈range (C.smoothingCircle s inside)) : ‖V x‖<r := by
    have vv := labels inside hx
    simpa only [side,if_true,mem_preimage,mem_ball_zero_iff] using! vv
  have out (x : Space) (hx : x∈range (C.smoothingCircle s (!inside))) : r<‖V x‖ := by
    have vv := labels (!inside) hx
    have ne : (!inside)≠inside := by cases inside <;> decide
    simpa only [side,if_neg ne,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le] using! vv
  obtain ⟨full,_⟩ := transverse_sphere_of_marked_regular_level D (cylinderExterior D (E.D.family s))
    (fun _ hp => hp.2) hk basic.1 basic.2.2.1 surgery (fun e => isCompact_range (emb e).continuous)
    tip V inn out Q.to_physical regular mnz
  exact (physical_sphere_iff_band_sphere surgery).mpr ⟨full⟩

theorem ordinary_comparison_of_standard_regular_span {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b) (inside : Bool)
    (split : SphereSeparated (range (C.smoothingCircle E.b inside)) (range (C.smoothingCircle E.b (!inside))))
    (make : StandardRegularSpan) :
    ∃ h>0, ∀ s∈Ioo (E.b-h) E.b, ∀ r∈Ioo E.b (E.b+h),
      s∈Ioo E.p E.b ∧ r∈Ioo E.b E.q ∧ (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family r)) :=
  ordinary_comparison_from_physical_spheres C fan inside split (compatible_of_standard_regular_span C inside make)

end
end Trefoil.OneHole.Extraction.ProofBlocks
