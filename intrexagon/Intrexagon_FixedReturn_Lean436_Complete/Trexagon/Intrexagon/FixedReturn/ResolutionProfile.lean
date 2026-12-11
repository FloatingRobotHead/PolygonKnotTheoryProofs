import Intrexagon.FixedReturn.OriginalResolution
import Intrexagon.FixedReturn.ShellTraceExchange

/-!
# Exact profile conversion from the original source to separator radius

The support condition on the private height makes the original suffix
literally unchanged.  The active chord is then reparameterized affinely by
the separator height, with the same pointwise transverse displacement.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

/-- A literal straight chord with a transverse displacement evaluated at
its original private height. -/
def heightBumpedChord (p : Space →L[ℝ] ℝ) (C D N : Space)
    (amp : ℝ) (χ : ℝ → ℝ) (u : ℝ) : Space :=
  edge C D u + (amp * χ (p (edge C D u))) • N

private theorem profile_zero_after {χ : ℝ → ℝ} {c d x : ℝ}
    (support : Function.support χ ⊆ Ioo c d) (dx : d ≤ x) : χ x = 0 := by
  by_contra nonzero
  exact not_lt_of_ge dx (support nonzero).2

/-- A bump supported strictly in the active height prefix leaves the entire
original suffix unchanged and has exactly the literal bumped-chord trace. -/
theorem advancing_bump_image
    (g : ℝ → Space) (p : Space →L[ℝ] ℝ) {c d e : ℝ}
    (cd : c < d) (de : d ≤ e) (height : ∀ x ∈ Icc c e, p (g x) = x)
    (amp : ℝ) (χ : ℝ → ℝ) (N : Space)
    (support : Function.support χ ⊆ Ioo c d) :
    (fun x => advancingChord g c d x + (amp * χ x) • N) '' Icc c e =
      heightBumpedChord p (g c) (g d) N amp χ '' Icc (0 : ℝ) 1 ∪ g '' Icc d e := by
  have positive : 0 < d-c := sub_pos.mpr cd
  have hc := height c ⟨le_rfl, cd.le.trans de⟩
  have hd := height d ⟨cd.le,de⟩
  have chordHeight (u : ℝ) : p (edge (g c) (g d) u) = c+u*(d-c) := by
    simp only [edge,map_add,map_smul,smul_eq_mul,hc,hd]
    ring
  ext Y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases xd : x ≤ d
    · left
      have hu : (x-c)/(d-c) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hx.1) positive.le,
          (div_le_one positive).mpr (sub_le_sub_right xd c)⟩
      have coord : c+((x-c)/(d-c))*(d-c)=x := by
        rw [div_mul_cancel₀ _ positive.ne']
        ring
      refine ⟨(x-c)/(d-c),hu,?_⟩
      dsimp only
      rw [advancingChord_on_prefix g hx.1 xd]
      simp only [heightBumpedChord,chordHeight,coord]
    · right
      have dx : d ≤ x := (lt_of_not_ge xd).le
      refine ⟨x,⟨dx,hx.2⟩,?_⟩
      simp only [advancingChord_after_cut g c dx,profile_zero_after support dx,
        mul_zero,zero_smul,add_zero]
  · rintro (⟨u,hu,rfl⟩ | ⟨x,hx,rfl⟩)
    · let x := c+u*(d-c)
      have cx : c ≤ x := by dsimp [x]; nlinarith [hu.1,positive]
      have xd : x ≤ d := by dsimp [x]; nlinarith [hu.2,positive]
      have fraction : (x-c)/(d-c)=u := by
        dsimp [x]
        field_simp [positive.ne']
        ring
      refine ⟨x,⟨cx,xd.trans de⟩,?_⟩
      dsimp only
      rw [advancingChord_on_prefix g cx xd,fraction]
      simp only [heightBumpedChord,chordHeight,x]
    · refine ⟨x,⟨cd.le.trans hx.1,hx.2⟩,?_⟩
      simp only [advancingChord_after_cut g c hx.1,profile_zero_after support hx.1,
        mul_zero,zero_smul,add_zero]

namespace HeightCoordinates

/-- Exact original-source trace identity: the only changed piece is CD;
the retained original suffix is present without displacement. -/
theorem bumpedSourceTrace_split
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (cd : c < d) (de : d ≤ e) (amp : ℝ) (χ : ℝ → ℝ) (N : Space)
    (support : Function.support χ ⊆ Ioo (p (K.curve c)) (p (K.curve d))) :
    H.bumpedSourceTrace c d e amp χ N =
      heightBumpedChord p (K.curve c) (K.curve d) N amp χ '' Icc (0 : ℝ) 1 ∪
        K.curve '' Icc d e := by
  have hd : d ∈ Icc l r := ⟨hc.1.trans cd.le,de.trans he.2⟩
  have heightCD : p (K.curve c) < p (K.curve d) := H.increasing hc hd cd
  have heightDE : p (K.curve d) ≤ p (K.curve e) := H.increasing.monotoneOn hd he de
  have graphHeight (x : ℝ) (hx : x ∈ Icc (p (K.curve c)) (p (K.curve e))) :
      p (H.graph x)=x := H.graph_height
    ⟨(H.increasing.monotoneOn (left_mem_Icc.mpr H.order.le) hc hc.1).trans hx.1,
      hx.2.trans (H.increasing.monotoneOn he (right_mem_Icc.mpr H.order.le) he.2)⟩
  rw [←H.bumpedSourceTrace_height_image hc he (cd.le.trans de) χ N,
    advancing_bump_image H.graph p heightCD heightDE graphHeight amp χ N support,
    H.graph_at hc,H.graph_at hd,H.graph_image hd he de]

end HeightCoordinates

/-- The physical profile expressed in the separator's radial-height coordinate. -/
def shellProfile (p : Space →L[ℝ] ℝ) (P V : Space)
    (amp : ℝ) (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  amp * χ (p (flatCapLine P V r))

theorem shellProfile_continuous (p : Space →L[ℝ] ℝ) (P V : Space)
    (amp : ℝ) {χ : ℝ → ℝ} (continuousχ : Continuous χ) :
    Continuous (shellProfile p P V amp χ) := by
  exact continuous_const.mul (continuousχ.comp (p.continuous.comp
    (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))))

theorem shellProfile_at_one (p : Space →L[ℝ] ℝ) (P V : Space)
    (amp : ℝ) {χ : ℝ → ℝ} (plateau : χ (p P) = 1) :
    shellProfile p P V amp χ 1 = amp := by
  simp only [shellProfile,flatCapLine,sub_self,zero_smul,add_zero,plateau,mul_one]

theorem shellProfile_abs_le (p : Space →L[ℝ] ℝ) (P V : Space)
    (amp : ℝ) {χ : ℝ → ℝ} (bounds : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    |shellProfile p P V amp χ r| ≤ |amp| := by
  rw [shellProfile,abs_mul,abs_of_nonneg (bounds _).1]
  exact mul_le_of_le_one_right (abs_nonneg amp) (bounds _).2

theorem shellProfile_support (p : Space →L[ℝ] ℝ) (P V : Space)
    (amp : ℝ) (χ : ℝ → ℝ) :
    Function.support (shellProfile p P V amp χ) ⊆
      (fun r => p (flatCapLine P V r)) ⁻¹' Function.support χ := by
  intro r nonzero
  exact (mul_ne_zero_iff.mp nonzero).2

theorem flatCapLine_private_height (p : Space →L[ℝ] ℝ) (P V : Space) (r : ℝ) :
    p (flatCapLine P V r) = p P + (r-1)*p V := by
  simp only [flatCapLine,map_add,map_smul,smul_eq_mul]

/-- A private-height support interval between two radial levels gives literal
zero displacement on both closed shell exteriors. The negative slope is the
orientation produced by the cleared separator on the advancing chord. -/
theorem shellProfile_zero_outside (p : Space →L[ℝ] ℝ) {P V : Space}
    (negative : p V < 0) (amp : ℝ) {χ : ℝ → ℝ} {r₀ r₁ : ℝ}
    (support : Function.support χ ⊆
      Ioo (p (flatCapLine P V r₁)) (p (flatCapLine P V r₀)))
    {r : ℝ} (outside : r ≤ r₀ ∨ r₁ ≤ r) :
    shellProfile p P V amp χ r = 0 := by
  have zero : χ (p (flatCapLine P V r)) = 0 := by
    by_contra nonzero
    have inside := support nonzero
    simp only [flatCapLine_private_height] at inside
    rcases outside with low | high
    · nlinarith [inside.2]
    · nlinarith [inside.1]
  simp only [shellProfile,zero,mul_zero]

/-- Explicit Euclidean control of every point in the shell curve. -/
theorem shellProfile_dist_le (p : Space →L[ℝ] ℝ) (P V N : Space)
    (amp : ℝ) {χ : ℝ → ℝ} (bounds : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    dist (flatCapCurve P V N (shellProfile p P V amp χ) r) P ≤
      |r-1| * ‖V‖ + |amp| * ‖N‖ := by
  have difference : flatCapCurve P V N (shellProfile p P V amp χ) r-P =
      (r-1) • V + shellProfile p P V amp χ r • N := by
    unfold flatCapCurve
    abel
  rw [dist_eq_norm,difference]
  calc
    ‖(r-1) • V + shellProfile p P V amp χ r • N‖ ≤
        ‖(r-1) • V‖ + ‖shellProfile p P V amp χ r • N‖ := norm_add_le _ _
    _ = |r-1| * ‖V‖ + |shellProfile p P V amp χ r| * ‖N‖ := by
      simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ |r-1| * ‖V‖ + |amp| * ‖N‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (shellProfile_abs_le p P V amp bounds r) (norm_nonneg N))

theorem shellProfile_mem_ball (p : Space →L[ℝ] ℝ) (P V N : Space)
    (amp : ℝ) {χ : ℝ → ℝ} (bounds : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {r radius : ℝ} (small : |r-1| * ‖V‖ + |amp| * ‖N‖ < radius) :
    flatCapCurve P V N (shellProfile p P V amp χ) r ∈ ball P radius :=
  (shellProfile_dist_le p P V N amp bounds r).trans_lt small

/-- The requested private-height support interval contains the crossing
height for every positive shell half-width. -/
theorem shellProfile_private_interval (p : Space →L[ℝ] ℝ) {P V : Space}
    (negative : p V < 0) {ε : ℝ} (positive : 0 < ε) :
    p P ∈ Ioo (p (flatCapLine P V (1+ε))) (p (flatCapLine P V (1-ε))) := by
  simp only [flatCapLine_private_height,mem_Ioo]
  constructor <;> nlinarith

theorem shellProfile_support_interval (p : Space →L[ℝ] ℝ) {P V : Space}
    (negative : p V < 0) (amp : ℝ) {χ : ℝ → ℝ} {r₀ r₁ : ℝ}
    (support : Function.support χ ⊆
      Ioo (p (flatCapLine P V r₁)) (p (flatCapLine P V r₀))) :
    Function.support (shellProfile p P V amp χ) ⊆ Ioo r₀ r₁ := by
  intro r nonzero
  constructor
  · by_contra low
    exact nonzero (shellProfile_zero_outside p negative amp support (.inl (not_lt.mp low)))
  · by_contra high
    exact nonzero (shellProfile_zero_outside p negative amp support (.inr (not_lt.mp high)))

/-- A single radial-width and amplitude estimate confines the complete
closed-shell graph, including both shell boundaries. -/
theorem shellProfile_confined (p : Space →L[ℝ] ℝ) (P V N : Space)
    {amp ε amplitudeBound radius : ℝ} {χ : ℝ → ℝ}
    (bounds : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (amplitude : |amp| ≤ amplitudeBound)
    (small : ε * ‖V‖ + amplitudeBound * ‖N‖ < radius) :
    ∀ r ∈ Icc (1-ε) (1+ε),
      flatCapCurve P V N (shellProfile p P V amp χ) r ∈ ball P radius := by
  intro r hr
  have width : |r-1| ≤ ε := abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  apply shellProfile_mem_ball p P V N amp bounds
  exact (add_le_add (mul_le_mul_of_nonneg_right width (norm_nonneg V))
    (mul_le_mul_of_nonneg_right amplitude (norm_nonneg N))).trans_lt small

/-- After the separator and its flat cap have been chosen, a smaller shell
and a positive amplitude bound always fit in that cap. -/
theorem exists_shellProfile_confined (p : Space →L[ℝ] ℝ) (P V N : Space)
    {ε₀ radius : ℝ} (widthPositive : 0 < ε₀) (radiusPositive : 0 < radius) :
    ∃ ε amplitudeBound : ℝ, 0 < ε ∧ ε < ε₀ ∧ 0 < amplitudeBound ∧
      ∀ (amp : ℝ) (χ : ℝ → ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
        |amp| < amplitudeBound → ∀ r ∈ Icc (1-ε) (1+ε),
          flatCapCurve P V N (shellProfile p P V amp χ) r ∈ ball P radius := by
  obtain ⟨width,widthPos,widthSmall⟩ := exists_pos_mul_lt (half_pos radiusPositive) ‖V‖
  obtain ⟨amplitudeBound,amplitudePos,amplitudeSmall⟩ :=
    exists_pos_mul_lt (half_pos radiusPositive) ‖N‖
  let ε := min (ε₀/2) width
  have positive : 0 < ε := lt_min (half_pos widthPositive) widthPos
  have smaller : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self widthPositive)
  have radialSmall : ε * ‖V‖ < radius/2 := by
    calc
      ε * ‖V‖ ≤ width * ‖V‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg V)
      _ < radius/2 := by simpa only [mul_comm] using widthSmall
  have small : ε * ‖V‖ + amplitudeBound * ‖N‖ < radius := by
    nlinarith [amplitudeSmall]
  refine ⟨ε,amplitudeBound,positive,smaller,amplitudePos,?_⟩
  intro amp χ bounds amplitude
  exact shellProfile_confined p P V N bounds amplitude.le small

/-- The separator parameterization of the original CD line, with its
inverse affine chord parameter made explicit. -/
theorem flatCapLine_eq_edge (height : Space →L[ℝ] ℝ)
    {F P C D : Space} {lam₀ : ℝ} (crossing : P = edge C D lam₀)
    (atCrossing : height (P-F) = 1) (nonzero : height (D-C) ≠ 0) (r : ℝ) :
    flatCapLine P (capChordDirection height C D) r =
      edge C D ((r-height (C-F))/height (D-C)) := by
  have atOne : height (C-F)+lam₀*height (D-C)=1 := by
    calc
      _ = height (edge C D lam₀-F) := by
        simp only [edge,map_sub,map_add,map_smul,smul_eq_mul]
        ring
      _ = 1 := by rw [←crossing]; exact atCrossing
  have formula : flatCapLine P (capChordDirection height C D) r =
      edge C D (lam₀+(r-1)/height (D-C)) := by
    simpa only [flatCapCurve,flatCapLine,zero_smul,add_zero] using
      (flatCapCurve_chord_formula height (N := (0 : Space)) crossing (fun _ => 0) r)
  rw [formula]
  congr 1
  field_simp [nonzero]
  nlinarith [atOne]

theorem capChordDirection_private_negative (height p : Space →L[ℝ] ℝ)
    {C D : Space} (negative : height (D-C) < 0) (increasing : p C < p D) :
    p (capChordDirection height C D) < 0 := by
  simp only [capChordDirection,map_smul,smul_eq_mul]
  exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr negative)
    (by rw [map_sub]; exact sub_pos.mpr increasing)

/-- Exact equality of the entire bumped active-chord trace and the shell
curve on its full radial-height interval. -/
theorem heightBumpedChord_image (height p : Space →L[ℝ] ℝ)
    {F P C D N : Space} {lam₀ : ℝ} (crossing : P = edge C D lam₀)
    (atCrossing : height (P-F) = 1) (negative : height (D-C) < 0)
    (amp : ℝ) (χ : ℝ → ℝ) :
    heightBumpedChord p C D N amp χ '' Icc (0 : ℝ) 1 =
      flatCapCurve P (capChordDirection height C D) N
        (shellProfile p P (capChordDirection height C D) amp χ) ''
          Icc (height (D-F)) (height (C-F)) := by
  have difference : height (D-C)=height (D-F)-height (C-F) := by
    simp only [map_sub]
    ring
  have lineAt (u : ℝ) :
      flatCapLine P (capChordDirection height C D)
        (height (C-F)+u*height (D-C)) = edge C D u := by
    rw [flatCapLine_eq_edge height crossing atCrossing negative.ne]
    congr 1
    rw [show height (C-F)+u*height (D-C)-height (C-F)=u*height (D-C) by ring,
      mul_div_cancel_right₀ _ negative.ne]
  have curveAt (u : ℝ) :
      flatCapCurve P (capChordDirection height C D) N
        (shellProfile p P (capChordDirection height C D) amp χ)
        (height (C-F)+u*height (D-C)) = heightBumpedChord p C D N amp χ u := by
    change flatCapLine P (capChordDirection height C D) _ +
      (amp * χ (p (flatCapLine P (capChordDirection height C D) _))) • N = _
    rw [lineAt]
    rfl
  ext Y
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨height (C-F)+u*height (D-C),⟨?_,?_⟩,curveAt u⟩
    · nlinarith [hu.2]
    · nlinarith [hu.1]
  · rintro ⟨r,hr,rfl⟩
    let u := (r-height (C-F))/height (D-C)
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hr.2) negative.le,?_⟩
      exact (div_le_one_of_neg negative).mpr (by linarith [hr.1])
    have inverse : height (C-F)+u*height (D-C)=r := by
      dsimp [u]
      rw [div_mul_cancel₀ _ negative.ne]
      ring
    refine ⟨u,hu,?_⟩
    rw [←curveAt,inverse]

/-- The full affine radial-height interval traces exactly the original
closed chord, with the project segment definition. -/
theorem flatCapLine_image (height : Space →L[ℝ] ℝ)
    {F P C D : Space} {lam₀ : ℝ} (crossing : P = edge C D lam₀)
    (atCrossing : height (P-F) = 1) (negative : height (D-C) < 0) :
    flatCapLine P (capChordDirection height C D) ''
      Icc (height (D-F)) (height (C-F)) = seg C D := by
  have lineImage : edge C D '' Icc (0 : ℝ) 1 =
      flatCapLine P (capChordDirection height C D) ''
        Icc (height (D-F)) (height (C-F)) := by
    simpa only [heightBumpedChord,shellProfile,flatCapCurve,flatCapLine,
      zero_mul,zero_smul,add_zero] using
      (heightBumpedChord_image height height (N := (0 : Space))
        crossing atCrossing negative 0 (fun _ => 0))
  rw [←lineImage]
  ext Y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,u.property,rfl⟩

/-- The radial-height-zero point of CD is D. If D is distinct from the
return center F, its line direction cannot be the normalized return ray. -/
theorem capChordDirection_ne_return_of_late_height (height : Space →L[ℝ] ℝ)
    {F P C D : Space} {lam₀ : ℝ} (crossing : P = edge C D lam₀)
    (atCrossing : height (P-F) = 1) (atD : height (D-F) = 0)
    (nonzero : height (D-C) ≠ 0) (different : D ≠ F) :
    capChordDirection height C D ≠ P-F := by
  have difference : height (D-C)=0-height (C-F) := by
    calc
      _ = height (D-F)-height (C-F) := by simp only [map_sub]; ring
      _ = _ := by rw [atD]
  have atZero : flatCapLine P (capChordDirection height C D) 0=D := by
    rw [flatCapLine_eq_edge height crossing atCrossing nonzero,
      ←difference,div_self nonzero]
    simp only [edge,sub_self,zero_smul,one_smul,zero_add]
  intro same
  apply different
  rw [←atZero,same]
  unfold flatCapLine
  module

namespace HeightCoordinates

/-- The complete original-source bump in precisely the separator coordinates
used by the full shell-exchange theorem, with its literal original suffix. -/
theorem bumpedSourceTrace_shell
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (cd : c < d) (de : d ≤ e) (height : Space →L[ℝ] ℝ)
    {F P : Space} {lam₀ : ℝ} (crossing : P = edge (K.curve c) (K.curve d) lam₀)
    (atCrossing : height (P-F) = 1) (negative : height (K.curve d-K.curve c) < 0)
    (amp : ℝ) (χ : ℝ → ℝ) (N : Space)
    (support : Function.support χ ⊆ Ioo (p (K.curve c)) (p (K.curve d))) :
    H.bumpedSourceTrace c d e amp χ N =
      flatCapCurve P (capChordDirection height (K.curve c) (K.curve d)) N
        (shellProfile p P (capChordDirection height (K.curve c) (K.curve d)) amp χ) ''
          Icc (height (K.curve d-F)) (height (K.curve c-F)) ∪
            K.curve '' Icc d e := by
  rw [H.bumpedSourceTrace_split hc he cd de amp χ N support,
    heightBumpedChord_image height p crossing atCrossing negative]

end HeightCoordinates
end
end Trefoil.FixedReturn
