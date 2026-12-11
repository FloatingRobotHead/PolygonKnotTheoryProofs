import Intrexagon.FixedReturn.ConeClearance
import Trefoil.Ambient

/-!
# A protected, compactly supported contraction

The cutoff is constructed from a closed protected set and the complement of
a large ball.  Its zero set on the retained compact set is exactly the
protected part.  The affine displacement has a proved global Lipschitz
bound, so the small-displacement engine supplies actual homeomorphisms and
jointly continuous inverses.
-/

namespace Trefoil.FixedReturn
open Set Metric OneHole OneHole.Extraction
open scoped Topology NNReal
noncomputable section

/-- A bounded affine field remains globally Lipschitz when its scalar
coefficient vanishes wherever the affine factor would be too large. -/
theorem bounded_cutoff_affine_lipschitz (M : Space) {χ : Space → ℝ}
    {L B : ℝ≥0} (lip : LipschitzWith L χ)
    (unit_bound : ∀ Y, |χ Y| ≤ 1)
    (affine_bound : ∀ Y, χ Y ≠ 0 → ‖M-Y‖ ≤ B) :
    LipschitzWith (1+L*B) (fun Y => χ Y • (M-Y)) := by
  have estimate (X Y : Space) (nonzero : χ Y ≠ 0) :
      dist (χ X • (M-X)) (χ Y • (M-Y)) ≤
        (1+(L : ℝ)*(B : ℝ))*dist X Y := by
    have difference : χ X • (M-X)-χ Y • (M-Y) =
        χ X • (Y-X)+(χ X-χ Y) • (M-Y) := by module
    have scalar : |χ X-χ Y| ≤ (L : ℝ)*dist X Y := by
      simpa only [Real.dist_eq] using lip.dist_le_mul X Y
    calc
      dist (χ X • (M-X)) (χ Y • (M-Y)) =
          ‖χ X • (Y-X)+(χ X-χ Y) • (M-Y)‖ := by
        rw [dist_eq_norm, difference]
      _ ≤ ‖χ X • (Y-X)‖+‖(χ X-χ Y) • (M-Y)‖ := norm_add_le _ _
      _ = |χ X| * dist X Y+|χ X-χ Y| * ‖M-Y‖ := by
        simp only [norm_smul, Real.norm_eq_abs, dist_eq_norm, norm_sub_rev]
      _ ≤ 1*dist X Y+((L : ℝ)*dist X Y)*(B : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (unit_bound X) dist_nonneg)
          (mul_le_mul scalar (affine_bound Y nonzero) (norm_nonneg _)
            (mul_nonneg L.property dist_nonneg))
      _ = (1+(L : ℝ)*(B : ℝ))*dist X Y := by ring
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]
  by_cases zeroY : χ Y = 0
  · by_cases zeroX : χ X = 0
    · simp only [zeroX, zeroY, zero_smul, dist_self]
      positivity
    · simpa only [dist_comm] using estimate Y X zeroX
  · exact estimate X Y zeroY

/-- The cutoff is one-Lipschitz, compactly supported, and positive exactly
off the protected set on the retained compact set.  No positive separation
between the retained and protected sets is required. -/
theorem compact_protected_cutoff (M : Space) {R P : Set Space}
    (compact : IsCompact R) (closed : IsClosed P) :
    ∃ (χ : Space → ℝ) (B : ℝ≥0),
      0 < B ∧ R ⊆ ball M B ∧ LipschitzWith 1 χ ∧ HasCompactSupport χ ∧
      (∀ Y, χ Y ∈ Icc (0 : ℝ) 1) ∧
      (∀ Y ∈ P, χ Y = 0) ∧
      (∀ Y ∈ R, χ Y = 0 ↔ Y ∈ P) ∧
      (∀ Y, Y ∉ ball M B → χ Y = 0) ∧
      LipschitzWith (1+B) (fun Y => χ Y • (M-Y)) := by
  classical
  obtain ⟨b, positive, contains⟩ := compact.isBounded.subset_ball_lt 0 M
  let B : ℝ≥0 := ⟨b, positive.le⟩
  let Q : Set Space := P ∪ (ball M b)ᶜ
  have Qclosed : IsClosed Q := closed.union isOpen_ball.isClosed_compl
  let χ (Y : Space) : ℝ := if Q.Nonempty then min 1 (infDist Y Q) else 1
  have lip : LipschitzWith 1 χ := by
    by_cases nonempty : Q.Nonempty
    · simpa [χ, nonempty, min_comm] using (lipschitz_infDist_pt Q).min_const 1
    · simpa [χ, nonempty] using
        (LipschitzWith.const' (K := 1) (1 : ℝ) : LipschitzWith 1 (fun _ : Space => 1))
  have bounds : ∀ Y, χ Y ∈ Icc (0 : ℝ) 1 := by
    intro Y
    dsimp only [χ]
    split_ifs
    · exact ⟨le_min zero_le_one infDist_nonneg, min_le_left _ _⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have zeros : ∀ Y ∈ Q, χ Y = 0 := by
    intro Y hY
    simp [χ, show Q.Nonempty from ⟨Y, hY⟩, infDist_zero_of_mem hY]
  have positive_off : ∀ Y, Y ∉ Q → 0 < χ Y := by
    intro Y hY
    dsimp only [χ]
    split_ifs with nonempty
    · exact lt_min zero_lt_one ((Qclosed.notMem_iff_infDist_pos nonempty).mp hY)
    · exact zero_lt_one
  have exterior : ∀ Y, Y ∉ ball M B → χ Y = 0 := by
    intro Y hY
    exact zeros Y (Or.inr hY)
  have support : HasCompactSupport χ := by
    apply HasCompactSupport.intro (isCompact_closedBall M (B : ℝ))
    intro Y hY
    exact exterior Y (fun in_ball => hY (ball_subset_closedBall in_ball))
  refine ⟨χ, B, positive, contains, lip, support, bounds, ?_, ?_, exterior, ?_⟩
  · intro Y hY
    exact zeros Y (Or.inl hY)
  · intro Y hY
    constructor
    · intro zero
      by_contra outside
      have off : Y ∉ Q := by
        rintro (in_protected | exterior)
        · exact outside in_protected
        · exact exterior (contains hY)
      have strict := positive_off Y off
      rw [zero] at strict
      exact (lt_irrefl (0 : ℝ)) strict
    · exact fun in_protected => zeros Y (Or.inl in_protected)
  · have bound : ∀ Y, χ Y ≠ 0 → ‖M-Y‖ ≤ B := by
      intro Y nonzero
      have inside : Y ∈ ball M B := by
        by_contra outside
        exact nonzero (exterior Y outside)
      simpa only [dist_eq_norm, norm_sub_rev] using (mem_ball.mp inside).le
    simpa only [one_mul] using bounded_cutoff_affine_lipschitz M lip
      (fun Y => by rw [abs_of_nonneg (bounds Y).1]; exact (bounds Y).2) bound

/-- A genuine ambient isotopy with the global prescribed displacement.
The support and the inverse continuity are conclusions of the construction. -/
theorem protected_contraction_motion (M : Space) {R P : Set Space}
    (compact : IsCompact R) (closed : IsClosed P) {δ : ℝ} (positive : 0 < δ) :
    ∃ (χ : Space → ℝ) (ε : ℝ) (B : ℝ≥0) (H : Time → Space ≃ₜ Space),
      ε ∈ Ioo (0 : ℝ) δ ∧ LipschitzWith 1 χ ∧ HasCompactSupport χ ∧
      (∀ Y, χ Y ∈ Icc (0 : ℝ) 1) ∧
      (∀ Y ∈ R, χ Y = 0 ↔ Y ∈ P) ∧
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ Y, H 0 Y = Y) ∧
      (∀ u Y, H u Y = Y+((u : ℝ)*ε*χ Y) • (M-Y)) ∧
      (∀ u Y, Y ∈ P → H u Y = Y) ∧
      ∀ u Y, Y ∉ ball M B → H u Y = Y := by
  obtain ⟨χ, B, _, _, lip, support, bounds, zeros, zero_iff, exterior, field_lip⟩ :=
    compact_protected_cutoff M compact closed
  let C : ℝ≥0 := 1+B
  let ε : ℝ := min (δ/2) (1/(2*((C : ℝ)+1)))
  have eps_pos : 0 < ε := by dsimp only [ε]; positivity
  have eps_lt : ε < δ := by
    exact (min_le_left _ _).trans_lt (by linarith)
  let e : ℝ≥0 := ⟨ε, eps_pos.le⟩
  have small : e*C < 1 := by
    apply NNReal.coe_lt_coe.mp
    change ε*(C : ℝ) < 1
    have lower : 0 < 2*((C : ℝ)+1) := by positivity
    have cap : ε*(2*((C : ℝ)+1)) ≤ 1 :=
      (le_div_iff₀ lower).mp (min_le_right _ _)
    nlinarith [C.property]
  let d (Y : Space) : Space := ε • (χ Y • (M-Y))
  have displacement_lip : LipschitzWith (e*C) d := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    change dist (ε • (χ X • (M-X))) (ε • (χ Y • (M-Y))) ≤ _
    rw [dist_eq_norm, ←smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg eps_pos.le]
    change ε*‖χ X • (M-X)-χ Y • (M-Y)‖ ≤ (ε*(C : ℝ))*dist X Y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (field_lip.dist_le_mul X Y) eps_pos.le
  obtain ⟨H, forward, inverse, formula⟩ := small_displacement_motion small displacement_lip
  have exact_formula : ∀ u Y, H u Y = Y+((u : ℝ)*ε*χ Y) • (M-Y) := by
    intro u Y
    rw [formula]
    simp only [d, smul_smul]
    ring_nf
  refine ⟨χ, ε, B, H, ⟨eps_pos, eps_lt⟩, lip, support, bounds, zero_iff,
    forward, inverse, ?_, exact_formula, ?_, ?_⟩
  · intro Y
    simp [exact_formula]
  · intro u Y hY
    simp [exact_formula, zeros Y hY]
  · intro u Y hY
    simp [exact_formula, exterior Y hY]

/-- The constructed isotopy clears the retained original pieces and the
fixed earlier chords from the late cone, while preserving any separately
verified protected-corner clearance.  The protected part of the retained
arc must already be clear of the cone. -/
theorem protected_early_path_contraction
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K)
    {R J C P : Set Space} (compact : IsCompact R) (closed : IsClosed P)
    (retained : R ⊆ originalArc K a l) (chords_protected : J ⊆ P)
    (corner_protected : C ⊆ P)
    (protected_clear : Disjoint (R ∩ P)
      (AlignedCut.sweep (K.curve b) (originalArc K r b)))
    (chords_clear : Disjoint J
      (AlignedCut.sweep (K.curve b) (originalArc K r b)))
    (corner_clear : Disjoint (R ∪ J) C) :
    ∃ (χ : Space → ℝ) (ε : ℝ),
      ε ∈ Ioo (0 : ℝ) 1 ∧ LipschitzWith 1 χ ∧ HasCompactSupport χ ∧
      (∀ Y, χ Y ∈ Icc (0 : ℝ) 1) ∧
      (∀ Y ∈ R, χ Y = 0 ↔ Y ∈ P) ∧
      AmbientIsotopicFixing P (R ∪ J)
        ((fun Y => Y+(ε*χ Y) • (((1/2 : ℝ) • (K.curve a+K.curve l))-Y)) '' R ∪ J) ∧
      Disjoint
        ((fun Y => Y+(ε*χ Y) • (((1/2 : ℝ) • (K.curve a+K.curve l))-Y)) '' R ∪ J)
        (AlignedCut.sweep (K.curve b) (originalArc K r b) ∪ C) := by
  obtain ⟨δ, hd, clear⟩ := retained_cutoff_clear_late_cone cut noHexagon
  let M : Space := (1/2 : ℝ) • (K.curve a+K.curve l)
  obtain ⟨χ, ε, B, H, he, lip, support, bounds, zero_iff,
    forward, inverse, start, formula, fixes, _⟩ :=
      protected_contraction_motion M compact closed hd.1
  let E : Set Space := (fun Y => Y+(ε*χ Y) • (M-Y)) '' R ∪ J
  have image_eq : (H 1) '' (R ∪ J) = E := by
    rw [image_union]
    congr 1
    · apply image_congr
      intro Y _
      simpa only [Set.Icc.coe_one, one_mul] using formula 1 Y
    · apply Set.Subset.antisymm
      · rintro _ ⟨Y, hY, rfl⟩
        simpa only [fixes 1 Y (chords_protected hY)] using hY
      · intro Y hY
        exact ⟨Y, hY, fixes 1 Y (chords_protected hY)⟩
  have zero_clear : Disjoint (R ∩ {Y | χ Y = 0})
      (AlignedCut.sweep (K.curve b) (originalArc K r b)) := by
    apply protected_clear.mono_left
    intro Y hY
    exact ⟨hY.1, (zero_iff Y hY.1).mp hY.2⟩
  have cone_clear : Disjoint E (AlignedCut.sweep (K.curve b) (originalArc K r b)) :=
    clear R J χ ε retained he (fun Y _ => bounds Y) zero_clear chords_clear
  have corner_still_clear : Disjoint E C := by
    rw [←image_eq]
    exact image_disjoint_of_injective_fixes (H 1).injective
      (fun Y hY => fixes 1 Y (corner_protected hY)) corner_clear
  refine ⟨χ, ε, ⟨he.1, he.2.trans_le hd.2⟩, lip, support, bounds, zero_iff,
    ?_, disjoint_union_right.mpr ⟨cone_clear, corner_still_clear⟩⟩
  exact ⟨H, forward, inverse, start, fixes, image_eq⟩

end
end Trefoil.FixedReturn
