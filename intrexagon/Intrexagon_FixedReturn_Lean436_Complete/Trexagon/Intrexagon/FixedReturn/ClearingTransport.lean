import Intrexagon.FixedReturn.ClearedSeparator
import Intrexagon.FixedReturn.StageAttachments
import Intrexagon.FixedReturn.ShellTraceExchange

/-!
# Transport of the actual remote trace through cone clearing

The clearing theorem supplies a complete ambient motion and a separator.
This file identifies the image of the actual remote pieces, proves that
they stay outside the fixed crossing ball, and places the entire original
active chord in the separator's trace set.
-/

namespace Trefoil.FixedReturn
open Set Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

/-- Splitting a segment at an interior point covers the complete segment,
including its endpoints. -/
theorem seg_subset_crossing_arms {A B P : Space} {w : ℝ}
    (hw : w ∈ Ioo (0:ℝ) 1) (crossing : P = edge A B w) :
    seg A B ⊆ cornerArms P A B := by
  rintro Y ⟨t,rfl⟩
  by_cases before : (t:ℝ) ≤ w
  · let q := (w-(t:ℝ))/w
    have qp : 0 ≤ q := div_nonneg (sub_nonneg.mpr before) hw.1.le
    have qo : q ≤ 1 := (div_le_one hw.1).mpr (by linarith [t.property.1])
    have coefficient : q*w = w-(t:ℝ) := div_mul_cancel₀ _ hw.1.ne'
    refine Or.inl ⟨⟨q,qp,qo⟩,?_⟩
    apply sub_eq_zero.mp
    calc
      edge P A q-edge A B t = (w-(t:ℝ)-q*w) • (B-A) := by
        rw [crossing]; unfold edge; module
      _ = 0 := by rw [coefficient,sub_self,zero_smul]
  · let q := ((t:ℝ)-w)/(1-w)
    have positive : 0 < 1-w := sub_pos.mpr hw.2
    have qp : 0 ≤ q := div_nonneg (sub_nonneg.mpr (lt_of_not_ge before).le) positive.le
    have qo : q ≤ 1 := (div_le_one positive).mpr (by linarith [t.property.2])
    have coefficient : q*(1-w) = (t:ℝ)-w := div_mul_cancel₀ _ positive.ne'
    refine Or.inr ⟨⟨q,qp,qo⟩,?_⟩
    apply sub_eq_zero.mp
    calc
      edge P B q-edge A B t = (w-(t:ℝ)+q*(1-w)) • (B-A) := by
        rw [crossing]; unfold edge; module
      _ = 0 := by rw [coefficient]; module

/-- Both complete crossing chords lie in the two protected triangles. -/
theorem crossing_chords_protected {A C D F P : Space} {v w : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (active : P = edge C D v) (ret : P = edge A F w)
    (T J B : Set Space) :
    seg C D ∪ seg A F ⊆ cornerProtection P A C D F T J B := by
  intro Y hY
  have early (h : Y ∈ cornerArms P A C) : Y ∈ cornerProtection P A C D F T J B :=
    Or.inl (Or.inl (Or.inr (cornerArms_subset_triangle _ _ _ h)))
  have late (h : Y ∈ cornerArms P F D) : Y ∈ cornerProtection P A C D F T J B :=
    Or.inl (Or.inr (cornerArms_subset_triangle _ _ _ h))
  rcases hY with chord | chord
  · rcases seg_subset_crossing_arms hv active chord with towardC | towardD
    · exact early (Or.inr towardC)
    · exact late (Or.inr towardD)
  · rcases seg_subset_crossing_arms hw ret chord with towardA | towardF
    · exact early (Or.inl towardA)
    · exact late (Or.inl towardF)

/-- The concrete geometry returned by clearing, with the actual remote
image and the whole active chord in one localized separator trace. -/
structure ClearedCrossingShell (F P C D N : Space) (remote fixedSet : Set Space) where
  move : Space ≃ₜ Space
  isotopic : ∀ S : Set Space, AmbientIsotopicFixing fixedSet S (move '' S)
  fixed : ∀ Y ∈ fixedSet, move Y = Y
  cloud : Set Space
  height : Space →L[ℝ] ℝ
  chart : Space ≃ₜ Space
  capRadius : ℝ
  shellWidth : ℝ
  cap_positive : 0 < capRadius
  width_bounds : shellWidth ∈ Ioo (0:ℝ) 1
  horizontal : height N = 0
  crossing_height : height (P-F) = 1
  late_height : height (D-F) = 0
  early_height : 1 < height (C-F)
  slope_negative : height (D-C) < 0
  chart_center : chart F = 0
  chart_crossing : ‖chart P‖ = 1
  flat : ∀ Y ∈ ball P capRadius, ‖chart Y‖ = height (Y-F)
  radial : ∀ r : ℝ, 0 < r → chart (F+r • (P-F)) = r • chart P
  localization : ∀ Y ∈ cloud, |‖chart Y‖-1| < shellWidth → Y ∈ ball P capRadius
  remote_inside : move '' remote ⊆ cloud
  remote_clear : Disjoint (move '' remote) (ball P capRadius)
  active_inside : seg C D ⊆ cloud
  cap_fixed : ball P capRadius ⊆ fixedSet

/-- Every fixed extra piece can be adjoined to the actual remote image
using the same constructed ambient motion. -/
theorem ClearedCrossingShell.transport
    {F P C D N : Space} {remote fixedSet extra : Set Space}
    (S : ClearedCrossingShell F P C D N remote fixedSet) (inside : extra ⊆ fixedSet) :
    AmbientIsotopic (remote ∪ extra) ((S.move '' remote) ∪ extra) := by
  have motion := (S.isotopic (remote ∪ extra)).forget
  have unchanged : S.move '' extra = extra := by
    ext Y
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      simpa only [S.fixed Z (inside hZ)] using hZ
    · intro hY
      exact ⟨Y,hY,S.fixed Y (inside hY)⟩
  rwa [image_union,unchanged] at motion

/-- Construct the shell geometry from the actual original crossing and
the proved protected clearing, without assuming any desired resolution
equivalence or any clearance of the moved remote trace. -/
theorem cleared_crossing_shell_exists
    {K : AnalyticKnot} {a l r b v w radius : ℝ}
    {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (N : Space) (transverse : G.normal N ≠ 0)
    {R J : Set Space} (compactR : IsCompact R) (compactJ : IsCompact J)
    (retained : R ⊆ originalArc K a l)
    (early_active : R ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve l})
    (late_active : originalArc K r b ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve r})
    (earlier_clear : Disjoint J
      (AlignedCut.sweep (K.curve b) (originalArc K r b) ∪
        triangleDisk P (K.curve b) (K.curve r)))
    (radius_positive : 0 < radius)
    (crossing_clear : Disjoint (R ∪ J ∪ originalArc K r b) (closedBall P radius))
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (active : P = edge (K.curve l) (K.curve r) v)
    (ret : P = edge (K.curve a) (K.curve b) w) :
    Nonempty (ClearedCrossingShell (K.curve b) P (K.curve l) (K.curve r) N
      (R ∪ J ∪ originalArc K r b)
      (cornerProtection P (K.curve a) (K.curve l) (K.curve r) (K.curve b)
        (originalArc K r b) J (closedBall P radius))) := by
  obtain ⟨E,height,chart,capRadius,ε,motion,_,capPositive,capWithin,width,
    horizontal,atCrossing,atLate,atEarly,slope,atF,_,_,atP,flat,radial,localization⟩ :=
    cleared_loop_has_flat_separator cut noHex N transverse compactR compactJ retained
      early_active late_active earlier_clear radius_positive crossing_clear hv hw active ret
  obtain ⟨H,forward,inverse,start,fixes,finish⟩ := motion
  let cloud := (originalArc K r b ∪ cornerArms P (K.curve b) (K.curve r)) ∪ E
  have protected_ball {Y : Space} (hY : Y ∈ ball P capRadius) :
      Y ∈ cornerProtection P (K.curve a) (K.curve l) (K.curve r) (K.curve b)
        (originalArc K r b) J (closedBall P radius) :=
    Or.inr ((mem_ball.mp hY).le.trans capWithin)
  have early_image {Y : Space}
      (hY : Y ∈ (R ∪ J) ∪ cornerArms P (K.curve a) (K.curve l)) : H 1 Y ∈ E := by
    rw [←finish]
    exact mem_image_of_mem _ hY
  refine ⟨{
    move := H 1
    isotopic := fun S => ⟨H,forward,inverse,start,fixes,rfl⟩
    fixed := fixes 1
    cloud := cloud
    height := height
    chart := chart
    capRadius := capRadius
    shellWidth := ε
    cap_positive := capPositive
    width_bounds := width
    horizontal := horizontal
    crossing_height := atCrossing
    late_height := atLate
    early_height := atEarly
    slope_negative := slope
    chart_center := atF
    chart_crossing := atP
    flat := flat
    radial := ?_
    localization := localization
    remote_inside := ?_
    remote_clear := ?_
    active_inside := ?_
    cap_fixed := fun _ hY => protected_ball hY
  }⟩
  · intro s hs
    rw [show K.curve b+s • (P-K.curve b)=edge (K.curve b) P s by unfold edge; module]
    exact radial P s hs
  · rintro Y ⟨Z,(early | late),rfl⟩
    · exact Or.inr (early_image (Or.inl early))
    · have fixed := fixes 1 Z (Or.inl (Or.inl (Or.inl (Or.inl late))))
      rw [fixed]
      exact Or.inl (Or.inl late)
  · apply Set.disjoint_left.mpr
    rintro Y ⟨Z,hZ,eq⟩ near
    have same : Z = Y := (H 1).injective (eq.trans (fixes 1 Y (protected_ball near)).symm)
    exact Set.disjoint_left.mp crossing_clear hZ
      (same ▸ (mem_ball.mp near).le.trans capWithin)
  · intro Y hY
    rcases seg_subset_crossing_arms hv active hY with early | late
    · have arm : Y ∈ cornerArms P (K.curve a) (K.curve l) := Or.inr early
      have fixed := fixes 1 Y (Or.inl (Or.inl (Or.inr
        (cornerArms_subset_triangle _ _ _ arm))))
      have inE := early_image (Or.inr arm)
      rw [fixed] at inE
      exact Or.inr inE
    · exact Or.inl (Or.inr (Or.inr late))

end
end Trefoil.FixedReturn
