import Intrexagon.FixedReturn.ShellResolution

/-!
# Extending shell exchange to the whole resolved trace

A compactly supported profile changes only the middle height interval of the
central chord. Thin-shell localization and the flat-cap equation force every
other chord point and every remote cleared point outside the moving shell.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric
open scoped Topology
noncomputable section

/-- The unchanged central chord, parameterized by separator height. -/
def flatCapLine (P V : Space) (r : ℝ) : Space := P + (r-1) • V

theorem flatCapLine_height (height : Space →L[ℝ] ℝ) {F P V : Space}
    (atCrossing : height (P-F) = 1) (slope : height V = 1) (r : ℝ) :
    height (flatCapLine P V r-F) = r := by
  have difference : flatCapLine P V r-F=(P-F)+(r-1) • V := by
    unfold flatCapLine; abel
  rw [difference]
  simp only [map_add,map_smul,smul_eq_mul,atCrossing,slope,mul_one]
  ring

/-- Split a literal bumped chord into its shell segment and its unchanged
outside-height portion, including both boundary points. -/
theorem flatCapCurve_split (P V N : Space) (b : ℝ → ℝ) {a d r₀ r₁ : ℝ}
    (left : a ≤ r₀) (_order : r₀ ≤ r₁) (right : r₁ ≤ d)
    (zero : ∀ r ∈ Icc a d, r ≤ r₀ ∨ r₁ ≤ r → b r = 0) :
    flatCapCurve P V N b '' Icc a d =
      flatCapLine P V '' {r | r ∈ Icc a d ∧ (r ≤ r₀ ∨ r₁ ≤ r)} ∪
        flatCapCurve P V N b '' Icc r₀ r₁ := by
  ext Y
  constructor
  · rintro ⟨r,hr,rfl⟩
    by_cases outside : r ≤ r₀ ∨ r₁ ≤ r
    · left
      exact ⟨r,⟨hr,outside⟩,by simp [flatCapCurve,flatCapLine,zero r hr outside]⟩
    · right
      exact ⟨r,⟨(lt_of_not_ge (not_or.mp outside).1).le,
        (lt_of_not_ge (not_or.mp outside).2).le⟩,rfl⟩
  · rintro (⟨r,⟨hr,outside⟩,rfl⟩ | ⟨r,hr,rfl⟩)
    · exact ⟨r,hr,by simp [flatCapCurve,flatCapLine,zero r hr outside]⟩
    · exact ⟨r,⟨left.trans hr.1,hr.2.trans right⟩,rfl⟩

/-- The untouched remainder is forced outside the shell by localization.
The norm identity is used only inside the prescribed flat cap. -/
theorem flat_shell_remainder_fixed
    (J : Space ≃ₜ Space) (height : Space →L[ℝ] ℝ)
    {F P V : Space} {a d r₀ r₁ : ℝ} {Q R U : Set Space}
    (atCrossing : height (P-F) = 1) (slope : height V = 1)
    (flat : ∀ Y ∈ U, ‖J Y‖ = height (Y-F))
    (localization : ∀ Y ∈ Q, r₀ < ‖J Y‖ → ‖J Y‖ < r₁ → Y ∈ U)
    (remote : R ⊆ Q) (remoteClear : Disjoint R U)
    (chord : flatCapLine P V '' Icc a d ⊆ Q) :
    R ∪ flatCapLine P V '' {r | r ∈ Icc a d ∧ (r ≤ r₀ ∨ r₁ ≤ r)} ⊆
      {Y : Space | ‖J Y‖ ≤ r₀ ∨ r₁ ≤ ‖J Y‖} := by
  intro Y hY
  by_contra notFixed
  have inner : r₀ < ‖J Y‖ := lt_of_not_ge (not_or.mp notFixed).1
  have outer : ‖J Y‖ < r₁ := lt_of_not_ge (not_or.mp notFixed).2
  rcases hY with hr | ⟨r,⟨hr,outside⟩,rfl⟩
  · exact disjoint_left.mp remoteClear hr (localization Y (remote hr) inner outer)
  · have onChord : flatCapLine P V r ∈ Q := chord ⟨r,hr,rfl⟩
    have normRadius : ‖J (flatCapLine P V r)‖=r := by
      rw [flat _ (localization _ onChord inner outer),flatCapLine_height height atCrossing slope]
    rw [normRadius] at inner outer
    rcases outside with low | high
    · exact not_lt_of_ge low inner
    · exact not_lt_of_ge high outer

private theorem union_fixed_remainder {A R S T : Set Space}
    (motion : AmbientIsotopicFixing A S T) (fixed : R ⊆ A) :
    AmbientIsotopicFixing A (R ∪ S) (R ∪ T) := by
  obtain ⟨H,cf,ci,start,fixes,finish⟩ := motion
  have imageR : H 1 '' R=R := by
    ext Y
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      simpa only [fixes 1 Z (fixed hZ)] using hZ
    · intro hY
      exact ⟨Y,hY,fixes 1 Y (fixed hY)⟩
  exact ⟨H,cf,ci,start,fixes,by rw [image_union,imageR,finish]⟩

/-- The shell exchange extends to both complete resolved traces.  Every
remote point and outside chord portion is proved fixed from the separator
geometry, while the return is fixed by the radial motion. -/
theorem flat_shell_full_bumps_ambient
    (J : Space ≃ₜ Space) (height normal : Space →L[ℝ] ℝ)
    {F P V N : Space} {Q R T U : Set Space} {a d r₀ r₁ : ℝ}
    (positive : 0 < r₀) (order : r₀ ≤ r₁) (left : a ≤ r₀) (right : r₁ ≤ d)
    (center : J F = 0) (unitCrossing : ‖J P‖ = 1)
    (alongReturn : ∀ r : ℝ, 0 < r → J (F + r • (P-F)) = r • J P)
    (atCrossing : height (P-F) = 1) (slope : height V = 1)
    (horizontal : height N = 0)
    (flat : ∀ Y ∈ U, ‖J Y‖ = height (Y-F))
    (returnPlane : normal (P-F) = 0) (chordPlane : normal V = 0)
    (transverse : normal N ≠ 0) (different : V ≠ P-F)
    (localization : ∀ Y ∈ Q, r₀ < ‖J Y‖ → ‖J Y‖ < r₁ → Y ∈ U)
    (remote : R ⊆ Q) (remoteClear : Disjoint R U)
    (chord : flatCapLine P V '' Icc a d ⊆ Q)
    (return_subset : T ⊆ (fun r : ℝ => F+r • (P-F)) '' Ici 0)
    (b₁ b₂ : ℝ → ℝ) (cb₁ : ContinuousOn b₁ (Icc r₀ r₁))
    (cb₂ : ContinuousOn b₂ (Icc r₀ r₁)) (central₁ : b₁ 1 ≠ 0) (central₂ : b₂ 1 ≠ 0)
    (confined₁ : ∀ r ∈ Icc r₀ r₁, flatCapCurve P V N b₁ r ∈ U)
    (confined₂ : ∀ r ∈ Icc r₀ r₁, flatCapCurve P V N b₂ r ∈ U)
    (zero₁ : ∀ r ∈ Icc a d, r ≤ r₀ ∨ r₁ ≤ r → b₁ r = 0)
    (zero₂ : ∀ r ∈ Icc a d, r ≤ r₀ ∨ r₁ ≤ r → b₂ r = 0) :
    AmbientIsotopicFixing
      ({Y : Space | ‖J Y‖ ≤ r₀ ∨ r₁ ≤ ‖J Y‖} ∪
        (fun r : ℝ => F+r • (P-F)) '' Ici 0)
      ((R ∪ T) ∪ flatCapCurve P V N b₁ '' Icc a d)
      ((R ∪ T) ∪ flatCapCurve P V N b₂ '' Icc a d) := by
  have endpoints : b₁ r₀=b₂ r₀ ∧ b₁ r₁=b₂ r₁ := by
    constructor
    · rw [zero₁ r₀ ⟨left,order.trans right⟩ (.inl le_rfl),
        zero₂ r₀ ⟨left,order.trans right⟩ (.inl le_rfl)]
    · rw [zero₁ r₁ ⟨left.trans order,right⟩ (.inr le_rfl),
        zero₂ r₁ ⟨left.trans order,right⟩ (.inr le_rfl)]
  have shell := flat_shell_bumps_ambient J height normal positive order center unitCrossing alongReturn
    atCrossing slope horizontal flat returnPlane chordPlane transverse different
    b₁ b₂ cb₁ cb₂ central₁ central₂ confined₁ confined₂ endpoints
  let outsideChord := flatCapLine P V '' {r | r ∈ Icc a d ∧ (r ≤ r₀ ∨ r₁ ≤ r)}
  have outsideFixed := flat_shell_remainder_fixed J height atCrossing slope flat localization
    remote remoteClear chord
  have fixed : (R ∪ T) ∪ outsideChord ⊆
      {Y : Space | ‖J Y‖ ≤ r₀ ∨ r₁ ≤ ‖J Y‖} ∪
        (fun r : ℝ => F+r • (P-F)) '' Ici 0 := by
    intro Y hY
    rcases hY with (hr | ht) | hc
    · exact Or.inl (outsideFixed (.inl hr))
    · exact Or.inr (return_subset ht)
    · exact Or.inl (outsideFixed (.inr hc))
  have full := union_fixed_remainder shell fixed
  rw [flatCapCurve_split P V N b₁ left order right zero₁,
    flatCapCurve_split P V N b₂ left order right zero₂]
  simpa only [outsideChord, union_assoc] using full

end
end Trefoil.FixedReturn
