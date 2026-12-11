import TrexagonCompat
import StandardTorusRadialMarks
import StandardTorusMatching
import StandardTorusProfileExtension
import StandardTorusGaugeOrder

namespace Trefoil.Diagram.StandardMatch
open Set Real Trefoil.OneHole.Extraction.SideDiagram TwoStrand
noncomputable section

noncomputable def triangularRadius (v : Plane) := (triangleGauge (unalignCentered v))⁻¹
noncomputable def pentagonalRadius (v : Plane) := (pentagonGauge (unalignCentered v))⁻¹

noncomputable def torusInnerRadius (v : Plane) :=
  (2-radiusGap (unitX (unalignCentered v)))/alignedLength (unalignCentered v)
noncomputable def torusOuterRadius (v : Plane) :=
  (2+radiusGap (unitX (unalignCentered v)))/alignedLength (unalignCentered v)

theorem gap_le_one {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : radiusGap x ≤ 1 := by
  have eq := cos_arccos hx.1 hx.2
  let t := arccos x/2
  have angle : 2*t=arccos x := by dsimp [t]; ring
  have range := radiusGap_cos t
  rw [angle,eq] at range
  rw [range]; exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩

theorem radius_profile_properties (v : Plane) (vn : v ≠ 0) :
    0<triangularRadius v ∧ 0<pentagonalRadius v ∧ 0<torusInnerRadius v ∧
    torusInnerRadius v≤torusOuterRadius v ∧
    (triangularRadius v=pentagonalRadius v ↔ torusInnerRadius v=torusOuterRadius v) := by
  have pn := unalign_nonzero vn
  have pos := alignedLength_pos pn
  have g := gauges_pos pn
  have bounds := unitX_bounds pn
  have cap := gap_le_one bounds
  have nonneg : 0≤radiusGap (unitX (unalignCentered v)) := sqrt_nonneg _
  refine ⟨inv_pos.mpr g.1,inv_pos.mpr g.2,div_pos (by linarith) pos,
    (div_le_div_iff_of_pos_right pos).mpr (by linarith),?_⟩
  simp only [triangularRadius,pentagonalRadius,inv_inj,torusInnerRadius,torusOuterRadius,div_left_inj' pos.ne']
  rw [gauge_eq]
  have equiv := radiusGap_vanishes bounds.1
  rw [on_negative_axis pn,on_positive_wedge pn] at equiv
  constructor
  · intro h
    have zero := equiv.mpr (by tauto)
    rw [zero]; ring
  · intro h
    have cases := equiv.mp (by linarith)
    tauto

theorem ordered_radius_continuous {v : Plane} (vn : v≠0) :
    ContinuousAt triangularRadius v ∧ ContinuousAt pentagonalRadius v ∧
    ContinuousAt torusInnerRadius v ∧ ContinuousAt torusOuterRadius v := by
  have p := unalign_nonzero vn
  have gp := gauges_pos p
  have ca : Continuous alignCentered := by unfold alignCentered; fun_prop
  have cl : Continuous alignedLength := by unfold alignedLength; fun_prop
  have cx : ContinuousAt unitX (unalignCentered v) :=
    (ca.fst.continuousAt.div cl.continuousAt (alignedLength_pos p).ne')
  have cg := radiusGap_continuous.continuousAt.comp (cx.comp unalign_continuous.continuousAt)
  have plen := (cl.comp unalign_continuous).continuousAt (x:=v)
  exact ⟨(gauges_continuous.1.comp unalign_continuous).continuousAt.inv₀ gp.1.ne',
    (gauges_continuous.2.comp unalign_continuous).continuousAt.inv₀ gp.2.ne',
    (continuousAt_const.sub cg).div plen (alignedLength_pos p).ne',
    (continuousAt_const.add cg).div plen (alignedLength_pos p).ne'⟩

theorem aligned_radial_match :
    ∃ F : Plane → Plane,
      (∀ S : Set Space, AmbientIsotopic S ((fun p => liftPoint (F (planar p)) (p 2)) '' S)) ∧
      ∀ v : Plane, ‖v‖=1 →
        F ((min (triangularRadius v) (pentagonalRadius v)) • v)=torusInnerRadius v • v ∧
        F ((max (triangularRadius v) (pentagonalRadius v)) • v)=torusOuterRadius v • v := by
  let a (p : Plane) := min (triangularRadius p) (pentagonalRadius p)
  let b (p : Plane) := max (triangularRadius p) (pentagonalRadius p)
  have e {p : Plane} (h : p≠0) : a p=b p ↔ torusInnerRadius p=torusOuterRadius p := by
    have raw := (radius_profile_properties p h).2.2.2.2
    change min _ _=max _ _ ↔ _
    rw [←raw]
    rcases le_total (triangularRadius p) (pentagonalRadius p) with k|k
    · rw [min_eq_left k,max_eq_right k]
    · rw [min_eq_right k,max_eq_left k]; exact eq_comm
  obtain ⟨ε,hε,A,B,C,D,hA,hC,AB,CD,coll,unit⟩ := extend_marks a b torusInnerRadius torusOuterRadius
    (fun p hp => (ordered_radius_continuous hp).1.min (ordered_radius_continuous hp).2.1)
    (fun p hp => (ordered_radius_continuous hp).1.max (ordered_radius_continuous hp).2.1)
    (fun _ hp => (ordered_radius_continuous hp).2.2.1)
    (fun _ hp => (ordered_radius_continuous hp).2.2.2)
    (fun p hp => lt_min (radius_profile_properties p hp).1 (radius_profile_properties p hp).2.1)
    (fun p hp => (radius_profile_properties p hp).2.2.1)
    (fun p _ => (min_le_left _ _).trans (le_max_left _ _))
    (fun p hp => (radius_profile_properties p hp).2.2.2.1) (fun _ hp => e hp)
  refine ⟨mapPlane ε A B C D, radial_ambient_motion hε A B C D hA hC AB CD coll,?_⟩
  intro p hu
  obtain ⟨a0,b0,c0,d0⟩ := unit p hu
  change mapPlane ε A B C D (a p • p)=_ ∧ mapPlane ε A B C D (b p • p)=_
  rw [←a0,←b0,←c0,←d0]
  exact mapPlane_marks hε A B C D hu (hA p) (AB p) (coll p).mp

end
end Trefoil.Diagram.StandardMatch
