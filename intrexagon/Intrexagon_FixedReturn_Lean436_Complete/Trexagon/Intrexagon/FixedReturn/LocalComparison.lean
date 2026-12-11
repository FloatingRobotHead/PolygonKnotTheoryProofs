import Intrexagon.FixedReturn.ClearingTransport
import Intrexagon.FixedReturn.ResolutionProfile

/-!
# Cone comparison for the actual physical resolution formulas

Choose the separator after the transverse direction, then choose a shell,
a private-height support interval and an amplitude bound.  Every resolution
with those bounds is fixed by the clearing motion.  The full shell exchange
therefore compares the actual original traces after undoing that motion.
-/

namespace Trefoil.FixedReturn
open Set Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

theorem seg_subset_crossing_ray {A F P : Space} {w : ℝ}
    (hw : w ∈ Ioo (0:ℝ) 1) (crossing : P = edge A F w) :
    seg A F ⊆ (fun r : ℝ => F+r • (P-F)) '' Ici 0 := by
  rintro Y ⟨t,rfl⟩
  have positive : 0 < 1-w := sub_pos.mpr hw.2
  let r := (1-(t:ℝ))/(1-w)
  have nonnegative : 0 ≤ r :=
    div_nonneg (sub_nonneg.mpr t.property.2) positive.le
  have coefficient : r*(1-w)=1-(t:ℝ) := div_mul_cancel₀ _ positive.ne'
  refine ⟨r,nonnegative,?_⟩
  apply sub_eq_zero.mp
  calc
    F+r • (P-F)-edge A F t = (r*(1-w)-(1-(t:ℝ))) • (A-F) := by
      rw [crossing]; unfold edge; module
    _ = 0 := by rw [coefficient,sub_self,zero_smul]

/-- The actual local resolutions are ambiently equivalent in the absence
of an inscribed trefoil. The support interval and amplitude bound are
constructed after the prescribed transverse direction. -/
theorem physical_resolutions_equivalent
    {K : AnalyticKnot} {a c d f v w : ℝ}
    {G : AnchoredGoodCut K a f} {P : Space}
    (cut : OriginalArcCut K a c d f G) (noHex : ¬HasTrefoilHexagon K)
    (p : Space →L[ℝ] ℝ) (N : Space) (transverse : G.normal N ≠ 0)
    (increasing : p (K.curve c) < p (K.curve d))
    {R J : Set Space} (compactR : IsCompact R) (compactJ : IsCompact J)
    (retained : R ⊆ originalArc K a c)
    (early_active : R ∩ seg (K.curve c) (K.curve d) ⊆ {K.curve c})
    (late_active : originalArc K d f ∩ seg (K.curve c) (K.curve d) ⊆ {K.curve d})
    (earlier_clear : Disjoint J
      (AlignedCut.sweep (K.curve f) (originalArc K d f) ∪
        triangleDisk P (K.curve f) (K.curve d)))
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (active : P = edge (K.curve c) (K.curve d) v)
    (ret : P = edge (K.curve a) (K.curve f) w) :
    ∃ lower upper bound : ℝ, p P ∈ Ioo lower upper ∧ 0 < bound ∧
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        Function.support χ ⊆ Ioo lower upper → χ (p P) = 1 →
        ∀ amp₁ amp₂ : ℝ, amp₁ ≠ 0 → amp₂ ≠ 0 → |amp₁| < bound → |amp₂| < bound →
          AmbientIsotopic
            (((R ∪ J ∪ originalArc K d f) ∪ seg (K.curve a) (K.curve f)) ∪
              heightBumpedChord p (K.curve c) (K.curve d) N amp₁ χ '' Icc (0:ℝ) 1)
            (((R ∪ J ∪ originalArc K d f) ∪ seg (K.curve a) (K.curve f)) ∪
              heightBumpedChord p (K.curve c) (K.curve d) N amp₂ χ '' Icc (0:ℝ) 1) := by
  obtain ⟨radius,radiusPositive,crossingClear⟩ :=
    crossing_ball_of_attachments cut compactR compactJ early_active late_active
      (disjoint_union_right.mp earlier_clear).2 hv active
  obtain ⟨S⟩ := cleared_crossing_shell_exists cut noHex N transverse compactR compactJ retained
    early_active late_active earlier_clear radiusPositive crossingClear hv hw active ret
  let V := capChordDirection S.height (K.curve c) (K.curve d)
  have slope : S.height V = 1 := capChordDirection_height S.height S.slope_negative.ne
  have privateNegative : p V < 0 :=
    capChordDirection_private_negative S.height p S.slope_negative increasing
  let width := min S.shellWidth (min 1 (S.height (K.curve c-K.curve f)-1))
  have widthPositive : 0 < width :=
    lt_min S.width_bounds.1 (lt_min zero_lt_one (sub_pos.mpr S.early_height))
  obtain ⟨ε,bound,positive,smaller,boundPositive,confined⟩ :=
    exists_shellProfile_confined p P V N widthPositive S.cap_positive
  have belowWidth : ε < S.shellWidth := smaller.trans_le (min_le_left _ _)
  have belowOne : ε < 1 := smaller.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have belowEarly : ε < S.height (K.curve c-K.curve f)-1 :=
    smaller.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have shellPositive : 0 < 1-ε := sub_pos.mpr belowOne
  have shellOrder : 1-ε ≤ 1+ε := by linarith
  have left : S.height (K.curve d-K.curve f) ≤ 1-ε := by
    rw [S.late_height]
    exact shellPositive.le
  have right : 1+ε ≤ S.height (K.curve c-K.curve f) := by linarith
  have localization : ∀ Y ∈ S.cloud, 1-ε < ‖S.chart Y‖ → ‖S.chart Y‖ < 1+ε →
      Y ∈ ball P S.capRadius := by
    intro Y inCloud inner outer
    apply S.localization Y inCloud
    exact (abs_lt.mpr ⟨by linarith,by linarith⟩).trans belowWidth
  have lineImage : flatCapLine P V ''
      Icc (S.height (K.curve d-K.curve f)) (S.height (K.curve c-K.curve f)) =
        seg (K.curve c) (K.curve d) :=
    flatCapLine_image S.height active S.crossing_height S.slope_negative
  have chordInside : flatCapLine P V ''
      Icc (S.height (K.curve d-K.curve f)) (S.height (K.curve c-K.curve f)) ⊆ S.cloud := by
    rw [lineImage]
    exact S.active_inside
  have onP : G.normal P = G.level := by
    rw [ret]
    simp only [edge,map_add,map_smul,smul_eq_mul,G.left_hit,G.right_hit]
    ring
  have returnPlane : G.normal (P-K.curve f) = 0 := by
    rw [map_sub,onP,G.right_hit,sub_self]
  have activePlane : G.normal (K.curve d-K.curve c) = 0 := by
    rw [map_sub,cut.hits.1,cut.hits.2,sub_self]
  have chordPlane : G.normal V = 0 := capChordDirection_normal S.height G.normal activePlane
  have different : V ≠ P-K.curve f :=
    capChordDirection_ne_return_of_late_height S.height active S.crossing_height S.late_height
      S.slope_negative.ne (curve_distinct_short K cut.order.2.2.1
        (by linarith [cut.order.1,cut.order.2.1,cut.order.2.2.2])).symm
  have chordProtected := crossing_chords_protected hv hw active ret
    (originalArc K d f) J (closedBall P radius)
  refine ⟨p (flatCapLine P V (1+ε)),p (flatCapLine P V (1-ε)),bound,
    shellProfile_private_interval p privateNegative positive,boundPositive,?_⟩
  intro χ continuousχ bounds support plateau amp₁ amp₂ nonzero₁ nonzero₂ small₁ small₂
  have continuousProfile (amp : ℝ) : Continuous (shellProfile p P V amp χ) :=
    shellProfile_continuous p P V amp continuousχ
  have zero (amp : ℝ) (r : ℝ) (outside : r ≤ 1-ε ∨ 1+ε ≤ r) :
      shellProfile p P V amp χ r = 0 :=
    shellProfile_zero_outside p privateNegative amp support outside
  have shell := flat_shell_full_bumps_ambient S.chart S.height G.normal
    shellPositive shellOrder left right S.chart_center S.chart_crossing S.radial
    S.crossing_height slope S.horizontal S.flat returnPlane chordPlane transverse different
    localization S.remote_inside S.remote_clear chordInside (seg_subset_crossing_ray hw ret)
    (shellProfile p P V amp₁ χ) (shellProfile p P V amp₂ χ)
    (continuousProfile amp₁).continuousOn (continuousProfile amp₂).continuousOn
    (by rw [shellProfile_at_one p P V amp₁ plateau]; exact nonzero₁)
    (by rw [shellProfile_at_one p P V amp₂ plateau]; exact nonzero₂)
    (confined amp₁ χ bounds small₁) (confined amp₂ χ bounds small₂)
    (fun r _ outside => zero amp₁ r outside) (fun r _ outside => zero amp₂ r outside)
  have extraFixed (amp : ℝ) (small : |amp| < bound) :
      seg (K.curve a) (K.curve f) ∪
        flatCapCurve P V N (shellProfile p P V amp χ) ''
          Icc (S.height (K.curve d-K.curve f)) (S.height (K.curve c-K.curve f)) ⊆
      cornerProtection P (K.curve a) (K.curve c) (K.curve d) (K.curve f)
        (originalArc K d f) J (closedBall P radius) := by
    rintro Y (onReturn | ⟨r,hr,rfl⟩)
    · exact chordProtected (Or.inr onReturn)
    · by_cases outside : r ≤ 1-ε ∨ 1+ε ≤ r
      · have onLine : flatCapLine P V r ∈ seg (K.curve c) (K.curve d) := by
          rw [←lineImage]
          exact ⟨r,hr,rfl⟩
        simpa only [flatCapCurve,zero amp r outside,zero_smul,add_zero,flatCapLine] using
          chordProtected (Or.inl onLine)
      · apply S.cap_fixed
        exact confined amp χ bounds small r
          ⟨(lt_of_not_ge (not_or.mp outside).1).le,(lt_of_not_ge (not_or.mp outside).2).le⟩
  have leftMotion := S.transport (extraFixed amp₁ small₁)
  have rightMotion := S.transport (extraFixed amp₂ small₂)
  have shellMotion := shell.forget
  simp only [union_assoc] at shellMotion leftMotion rightMotion
  have comparison := leftMotion.trans (shellMotion.trans rightMotion.symm)
  rw [heightBumpedChord_image S.height p active S.crossing_height S.slope_negative,
    heightBumpedChord_image S.height p active S.crossing_height S.slope_negative]
  simpa only [V,union_assoc] using comparison

end
end Trefoil.FixedReturn
