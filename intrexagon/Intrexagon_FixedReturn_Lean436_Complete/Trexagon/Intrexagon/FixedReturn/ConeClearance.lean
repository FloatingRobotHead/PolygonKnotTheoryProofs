import Intrexagon.FixedReturn.AnchoredRecognition
import Trefoil.RadialSeparatingSphere

/-!
# Point-dependent cone clearing on retained original arcs

The scale may approach zero.  Points where it is zero must already miss the
late cone, and the earlier replacement chords are kept as a separate fixed
set.  The statements here prove set clearance, not existence of an ambient
isotopy.  A final adapter records what follows when an actual clearing
homeomorphism fixing a protected corner has also been constructed.
-/

namespace Trefoil.FixedReturn
open Set OneHole OneHole.Extraction
noncomputable section

/-- Contract each point toward M by its own scalar amount. -/
def pointwiseContraction (M : Space) (η : Space → ℝ) (Y : Space) : Space :=
  shifted M (η Y) Y

theorem pointwiseContraction_eq_displacement (M : Space) (η : Space → ℝ) (Y : Space) :
    pointwiseContraction M η Y = Y+(η Y) • (M-Y) := by
  unfold pointwiseContraction shifted
  module

/-- Uniform positive-scale clearance permits a varying scale. The zero locus
is handled explicitly and needs no positive lower bound. -/
theorem pointwise_contraction_disjoint {M : Space} {δ : ℝ} {S R T : Set Space}
    (clear : ∀ ε ∈ Ioo (0 : ℝ) δ, Disjoint (shifted M ε '' S) T)
    (retained : R ⊆ S) (η : Space → ℝ)
    (bounds : ∀ Y ∈ R, η Y ∈ Ico (0 : ℝ) δ)
    (zero_clear : Disjoint (R ∩ {Y | η Y = 0}) T) :
    Disjoint (pointwiseContraction M η '' R) T := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨Y, hY, rfl⟩ hit
  by_cases zero : η Y = 0
  · have original_hit : Y ∈ T := by
      simpa [pointwiseContraction, shifted, zero] using hit
    exact Set.disjoint_left.mp zero_clear ⟨hY, zero⟩ original_hit
  · have positive : η Y ∈ Ioo (0 : ℝ) δ :=
      ⟨lt_of_le_of_ne (bounds Y hY).1 (Ne.symm zero), (bounds Y hY).2⟩
    exact Set.disjoint_left.mp (clear (η Y) positive) ⟨Y, retained hY, rfl⟩ hit

/-- One bound works for every retained subset, every earlier chord set, and
every allowed point-dependent contraction scale. -/
theorem retained_and_fixed_early_clear_late_cone
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (R J : Set Space) (η : Space → ℝ),
      R ⊆ originalArc K a l →
      (∀ Y ∈ R, η Y ∈ Ico (0 : ℝ) δ) →
      Disjoint (R ∩ {Y | η Y = 0})
        (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      Disjoint J (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      Disjoint
        (pointwiseContraction ((1/2 : ℝ) • (K.curve a+K.curve l)) η '' R ∪ J)
        (AlignedCut.sweep (K.curve b) (originalArc K r b)) := by
  obtain ⟨δ, hd, clear⟩ := early_arc_clears_late_cone_at_all_small_scales cut noHexagon
  refine ⟨δ, hd, fun R J η retained bounds zero_clear fixed_clear => ?_⟩
  exact disjoint_union_left.mpr
    ⟨pointwise_contraction_disjoint clear retained η bounds zero_clear, fixed_clear⟩

/-- The customary cutoff eta(Y)=epsilon*chi(Y) satisfies the varying-scale
condition. The cutoff may vanish or have no positive lower bound. -/
theorem retained_cutoff_clear_late_cone
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (R J : Set Space) (χ : Space → ℝ) (ε : ℝ),
      R ⊆ originalArc K a l → ε ∈ Ioo (0 : ℝ) δ →
      (∀ Y ∈ R, χ Y ∈ Icc (0 : ℝ) 1) →
      Disjoint (R ∩ {Y | χ Y = 0})
        (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      Disjoint J (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      Disjoint
        ((fun Y => Y+(ε*χ Y) • (((1/2 : ℝ) • (K.curve a+K.curve l))-Y)) '' R ∪ J)
        (AlignedCut.sweep (K.curve b) (originalArc K r b)) := by
  obtain ⟨δ, hd, clear⟩ := retained_and_fixed_early_clear_late_cone cut noHexagon
  refine ⟨δ, hd, ?_⟩
  intro R J χ ε retained he bounds zero_clear fixed_clear
  have scale_bounds : ∀ Y ∈ R, ε*χ Y ∈ Ico (0 : ℝ) δ := by
    intro Y hY
    refine ⟨mul_nonneg he.1.le (bounds Y hY).1, ?_⟩
    calc
      ε*χ Y ≤ ε*1 := mul_le_mul_of_nonneg_left (bounds Y hY).2 he.1.le
      _ < δ := by simpa using he.2
  have scale_zero_clear : Disjoint (R ∩ {Y | ε*χ Y = 0})
      (AlignedCut.sweep (K.curve b) (originalArc K r b)) := by
    apply zero_clear.mono_left
    intro Y hY
    exact ⟨hY.1, (mul_eq_zero.mp hY.2).resolve_left he.1.ne'⟩
  have result := clear R J (fun Y => ε*χ Y) retained scale_bounds scale_zero_clear fixed_clear
  have formula : pointwiseContraction ((1/2 : ℝ) • (K.curve a+K.curve l)) (fun Y => ε*χ Y) =
      fun Y => Y+(ε*χ Y) • (((1/2 : ℝ) • (K.curve a+K.curve l))-Y) := by
    funext Y
    exact pointwiseContraction_eq_displacement _ _ Y
  rw [formula] at result
  exact result

/-- An injective map cannot move a point into a set that it fixes pointwise. -/
theorem image_disjoint_of_injective_fixes {f : Space → Space} {S C : Set Space}
    (injective : Function.Injective f) (fixes : ∀ Y ∈ C, f Y = Y)
    (clear : Disjoint S C) : Disjoint (f '' S) C := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨Y, hY, rfl⟩ hit
  have eq : f Y = Y := injective (fixes (f Y) hit)
  exact Set.disjoint_left.mp clear hY (eq ▸ hit)

/-- If an actual homeomorphism realizes the prescribed contraction and fixes
the earlier chords, its image is the intended edited early path. -/
theorem homeomorph_image_retained_union
    (H : Space ≃ₜ Space) (M : Space) (η : Space → ℝ) (R J : Set Space)
    (on_retained : ∀ Y ∈ R, H Y = pointwiseContraction M η Y)
    (fixes_chords : ∀ Y ∈ J, H Y = Y) :
    H '' (R ∪ J) = pointwiseContraction M η '' R ∪ J := by
  have moved : H '' R = pointwiseContraction M η '' R := image_congr on_retained
  have fixed : H '' J = J := by
    ext Y
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      simpa only [fixes_chords Z hZ] using hZ
    · intro hY
      exact ⟨Y, hY, fixes_chords Y hY⟩
  rw [image_union, moved, fixed]

/-- Corner protection is a consequence of an actual fixing homeomorphism and
the original corner clearance. Neither hypothesis is supplied by cone clearance. -/
theorem contracted_union_disjoint_fixed_corner
    (H : Space ≃ₜ Space) (M : Space) (η : Space → ℝ) (R J C : Set Space)
    (on_retained : ∀ Y ∈ R, H Y = pointwiseContraction M η Y)
    (fixes_chords : ∀ Y ∈ J, H Y = Y)
    (fixes_corner : ∀ Y ∈ C, H Y = Y)
    (original_clear : Disjoint (R ∪ J) C) :
    Disjoint (pointwiseContraction M η '' R ∪ J) C := by
  rw [←homeomorph_image_retained_union H M η R J on_retained fixes_chords]
  exact image_disjoint_of_injective_fixes H.injective fixes_corner original_clear

/-- Combine the proved late-cone clearance with a separately protected corner.
This statement intentionally requires the corner's original clearance and an
actual realizing homeomorphism. It does not assert existence of that motion. -/
theorem retained_path_clears_cone_and_fixed_corner
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (R J C : Set Space) (η : Space → ℝ)
      (H : Space ≃ₜ Space),
      R ⊆ originalArc K a l →
      (∀ Y ∈ R, η Y ∈ Ico (0 : ℝ) δ) →
      Disjoint (R ∩ {Y | η Y = 0})
        (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      Disjoint J (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      (∀ Y ∈ R, H Y = pointwiseContraction ((1/2 : ℝ) • (K.curve a+K.curve l)) η Y) →
      (∀ Y ∈ J, H Y = Y) → (∀ Y ∈ C, H Y = Y) →
      Disjoint (R ∪ J) C →
      Disjoint
        (pointwiseContraction ((1/2 : ℝ) • (K.curve a+K.curve l)) η '' R ∪ J)
        (AlignedCut.sweep (K.curve b) (originalArc K r b) ∪ C) := by
  obtain ⟨δ, hd, clear⟩ := retained_and_fixed_early_clear_late_cone cut noHexagon
  refine ⟨δ, hd, ?_⟩
  intro R J C η H retained bounds zero_clear fixed_clear on_retained fixes_chords fixes_corner original_clear
  exact disjoint_union_right.mpr
    ⟨clear R J η retained bounds zero_clear fixed_clear,
      contracted_union_disjoint_fixed_corner H _ η R J C on_retained fixes_chords
        fixes_corner original_clear⟩

/-- The existing radial separator works about any specified cone vertex.
The compact sets must be strictly separated; this does not cover two loops
which still share the crossing point. -/
theorem radial_separator_of_cone_clearance (F : Space) {L E : Set Space}
    (late_compact : IsCompact L) (early_compact : IsCompact E) (terminal : F ∈ L)
    (clear : Disjoint E (AlignedCut.sweep F L)) :
    ∃ H : Space ≃ₜ Space,
      MapsTo H L (Metric.ball 0 1) ∧ MapsTo H E (Metric.closedBall 0 1)ᶜ ∧ H F = 0 ∧
      ∀ Y (c : ℝ), 0 < c → H (edge F Y c) = c • H Y := by
  let shift := Homeomorph.subRight F
  have shifted_clear : Disjoint (radial (shift '' L)) (shift '' E) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨c, _⟩, ⟨hc, ⟨Y, hY, rfl⟩⟩, rfl⟩ ⟨Z, hZ, eq⟩
    change Z-F = c • (Y-F) at eq
    have on_generator : edge F Y c = Z := by
      calc
        _ = F+c • (Y-F) := by unfold edge; module
        _ = Z := by rw [←eq]; abel
    exact Set.disjoint_left.mp clear hZ ⟨c, hc, Y, hY, on_generator.symm⟩
  have origin : (0 : Space) ∈ shift '' L := ⟨F, terminal, by simp [shift]⟩
  obtain ⟨radialMap, late, early, at_zero, along_rays, _⟩ :=
    sphere_of_clear_radial_contraction (late_compact.image shift.continuous)
      (early_compact.image shift.continuous) origin shifted_clear
  let H := shift.trans radialMap
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    exact late (mem_image_of_mem shift hY)
  · intro Y hY
    exact early (mem_image_of_mem shift hY)
  · change radialMap (F-F) = 0
    simpa only [sub_self] using at_zero
  · intro Y c hc
    change radialMap (edge F Y c-F) = c • radialMap (Y-F)
    rw [show edge F Y c-F = c • (Y-F) by unfold edge; module]
    exact along_rays (Y-F) c hc

/-- Continuous cutoff contraction therefore gives a genuine radial separating
homeomorphism for the retained/fixed early pieces and the original late arc.
The crossing corner pieces have deliberately not been added to either set. -/
theorem retained_pieces_have_radial_separator
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (R J : Set Space) (η : Space → ℝ),
      IsCompact R → IsCompact J → Continuous η →
      R ⊆ originalArc K a l →
      (∀ Y ∈ R, η Y ∈ Ico (0 : ℝ) δ) →
      Disjoint (R ∩ {Y | η Y = 0})
        (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      Disjoint J (AlignedCut.sweep (K.curve b) (originalArc K r b)) →
      ∃ H : Space ≃ₜ Space,
        MapsTo H (originalArc K r b) (Metric.ball 0 1) ∧
        MapsTo H
          (pointwiseContraction ((1/2 : ℝ) • (K.curve a+K.curve l)) η '' R ∪ J)
          (Metric.closedBall 0 1)ᶜ ∧ H (K.curve b) = 0 ∧
        ∀ Y (c : ℝ), 0 < c → H (edge (K.curve b) Y c) = c • H Y := by
  obtain ⟨δ, hd, clear⟩ := retained_and_fixed_early_clear_late_cone cut noHexagon
  refine ⟨δ, hd, ?_⟩
  intro R J η compactR compactJ contη retained bounds zero_clear fixed_clear
  have contract_cont : Continuous
      (pointwiseContraction ((1/2 : ℝ) • (K.curve a+K.curve l)) η) := by
    unfold pointwiseContraction shifted
    fun_prop
  have curve_cont := (K.analytic.contDiff (n := 1)).continuous
  have late_compact : IsCompact (originalArc K r b) := isCompact_Icc.image curve_cont
  have terminal : K.curve b ∈ originalArc K r b :=
    ⟨b, ⟨cut.order.2.2.1.le, le_rfl⟩, rfl⟩
  exact radial_separator_of_cone_clearance (K.curve b) late_compact
    ((compactR.image contract_cont).union compactJ) terminal
    (clear R J η retained bounds zero_clear fixed_clear)

end
end Trefoil.FixedReturn
