import Trefoil.RadialSeparatingSphere

/-!
# A radial separator with a prescribed planar cap

The two compact traces may share one point.  Away from a crossing
neighborhood, compact radial separation gives an ordinary positive radius.
A continuous blend with the prescribed plane radius keeps the strict
inequalities and agrees with that plane on a smaller angular cap.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric
open scoped Topology
open private separating_radius rayDirection positive_ray_direction continuous_radial_scale
  from Trefoil.RadialSeparatingSphere
noncomputable section

def radialDirection (Y : Space) : Space := ‖Y‖⁻¹ • Y

theorem radialDirection_rep (Y : Space) : Y = ‖Y‖ • radialDirection Y := by
  by_cases zero : Y = 0
  · simp [radialDirection, zero]
  · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr zero) Y).symm

theorem radialDirection_continuousAt {Y : Space} (nonzero : Y ≠ 0) :
    ContinuousAt radialDirection Y :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr nonzero)).smul continuousAt_id

/-- Strict height inequalities on one ray persist in an angular neighborhood
for a compact remote trace.  The ray equation avoids a continuity assertion
for normalization at the origin. -/
theorem compact_ray_height_neighborhood {S : Set Space} (compact : IsCompact S)
    (d : Space) (h : Space → ℝ) (continuous : Continuous h)
    (on_ray : ∀ Y ∈ S, Y = ‖Y‖ • d → h Y < 0) :
    ∃ r > 0, ∀ Y ∈ S, dist (radialDirection Y) d < r → h Y < 0 := by
  have open_ray : IsOpen {p : Space × Space | p.2 ≠ ‖p.2‖ • p.1} :=
    isOpen_ne_fun continuous_snd (continuous_snd.norm.smul continuous_fst)
  have nearby : ∀ᶠ v in 𝓝 d, ∀ Y ∈ S, Y ≠ ‖Y‖ • v ∨ h Y < 0 := by
    apply compact.eventually_forall_of_forall_eventually
    intro Y hY
    apply (open_ray.union (isOpen_lt (continuous.comp continuous_snd) continuous_const)).mem_nhds
    exact or_iff_not_imp_left.mpr (fun equation => on_ray Y hY (not_not.mp equation))
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp nearby
  refine ⟨r, positive, ?_⟩
  intro Y hY close
  exact (inside close Y hY).resolve_left (not_not.mpr (radialDirection_rep Y))

/-- Compactness propagates the axial inequality to a cap when the local
crossing pieces already lie on the required side of the plane. -/
theorem angular_height_of_local_and_axial
    {S U : Set Space} (compact : IsCompact S) (openU : IsOpen U)
    {X : Space} (inU : X ∈ U) (h : Space → ℝ) (continuous : Continuous h)
    (local_height : ∀ Y ∈ S ∩ U, Y ≠ X → h Y < 0)
    (axial_height : ∀ Y ∈ S, Y ≠ X →
      Y = ‖Y‖ • radialDirection X → h Y < 0) :
    ∃ r > 0, ∀ Y ∈ S, Y ≠ X →
      dist (radialDirection Y) (radialDirection X) < r → h Y < 0 := by
  have remote_compact : IsCompact (S \ U) := compact.diff openU
  obtain ⟨r, positive, remote⟩ := compact_ray_height_neighborhood remote_compact
    (radialDirection X) h continuous (fun Y hY equation =>
      axial_height Y hY.1 (fun same => hY.2 (same ▸ inU)) equation)
  refine ⟨r, positive, ?_⟩
  intro Y hY different close
  by_cases local_mem : Y ∈ U
  · exact local_height Y ⟨hY, local_mem⟩ different
  · exact remote Y ⟨hY, local_mem⟩ close

private def capWeight (d₀ : Space) (inner outer : ℝ) (d : Space) : ℝ :=
  max 0 (min 1 ((outer-dist d d₀)/(outer-inner)))

private theorem capWeight_bounds (d₀ : Space) (inner outer : ℝ) (d : Space) :
    capWeight d₀ inner outer d ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem capWeight_inner (d₀ : Space) {inner outer : ℝ}
    (gap : inner < outer) {d : Space} (near : dist d d₀ ≤ inner) :
    capWeight d₀ inner outer d = 1 := by
  have quotient : 1 ≤ (outer-dist d d₀)/(outer-inner) :=
    (one_le_div (sub_pos.mpr gap)).mpr (by linarith)
  simp only [capWeight, min_eq_left quotient, max_eq_right zero_le_one]

private theorem capWeight_support (d₀ : Space) {inner outer : ℝ}
    (gap : inner < outer) {d : Space}
    (positive : 0 < capWeight d₀ inner outer d) : dist d d₀ < outer := by
  by_contra outside
  have quotient : (outer-dist d d₀)/(outer-inner) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr gap).le
  have zero : capWeight d₀ inner outer d = 0 :=
    max_eq_left ((min_le_right _ _).trans quotient)
  rw [zero] at positive
  exact (lt_irrefl (0 : ℝ)) positive

/-- Given the concrete cap inequalities, construct a positive continuous
radius and an actual radial homeomorphism.  It sends the shared point to the
unit sphere, separates every other trace point strictly, and has radial
coordinate equal to the chosen linear height on a smaller cap. -/
theorem shared_point_separator_of_cap
    {S T : Set Space} (late_compact : IsCompact S) (early_compact : IsCompact T)
    (origin : (0 : Space) ∈ S) {X : Space} (_late_crossing : X ∈ S)
    (height : Space →L[ℝ] ℝ) (at_crossing : height X = 1)
    (clear : radial S ∩ T ⊆ {X}) {cap : ℝ} (cap_positive : 0 < cap)
    (late_cap : ∀ Y ∈ S, Y ≠ X →
      dist (radialDirection Y) (radialDirection X) < cap → height Y < 1)
    (early_cap : ∀ Y ∈ T, Y ≠ X →
      dist (radialDirection Y) (radialDirection X) < cap → 1 < height Y) :
    ∃ (ρ : Space → ℝ) (H : Space ≃ₜ Space) (inner : ℝ),
      0 < inner ∧ Continuous ρ ∧ (∀ d, 0 < ρ d) ∧
      (∀ Y, H Y = (ρ (radialDirection Y))⁻¹ • Y) ∧ H 0 = 0 ∧
      MapsTo H (S \ {X}) (ball 0 1) ∧
      MapsTo H (T \ {X}) (closedBall 0 1)ᶜ ∧ ‖H X‖ = 1 ∧
      (∀ Y, dist (radialDirection Y) (radialDirection X) ≤ inner → ‖H Y‖ = height Y) ∧
      ∀ Y (c : ℝ), 0 < c → H (c • Y) = c • H Y := by
  have nonzero : X ≠ 0 := by
    intro zero
    simp [zero] at at_crossing
  let d₀ := radialDirection X
  have dir_height : 0 < height d₀ := by
    dsimp [d₀, radialDirection]
    simp only [map_smul, smul_eq_mul, at_crossing, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr nonzero)
  let c₀ : ℝ := height d₀/2
  have cpos : 0 < c₀ := half_pos dir_height
  have height_near : ∀ᶠ d in 𝓝 d₀, c₀ < height d :=
    continuousAt_const.eventually_lt height.continuous.continuousAt (half_lt_self dir_height)
  obtain ⟨cap₂, cap₂_positive, cap_height⟩ := Metric.mem_nhds_iff.mp height_near
  let outer : ℝ := min cap cap₂
  let inner : ℝ := outer/2
  have outer_positive : 0 < outer := lt_min cap_positive cap₂_positive
  have inner_positive : 0 < inner := half_pos outer_positive
  have gap : inner < outer := half_lt_self outer_positive
  have height_positive {d : Space} (near : dist d d₀ < outer) : c₀ ≤ height d :=
    (cap_height (near.trans_le (min_le_right _ _))).le
  have direction_continuous := radialDirection_continuousAt nonzero
  obtain ⟨r, rpos, crossing_near⟩ := Metric.continuousAt_iff.mp direction_continuous
    inner inner_positive
  let remote : Set Space := T \ ball X r
  have remote_compact : IsCompact remote := early_compact.diff isOpen_ball
  have remote_clear : Disjoint (radial S) remote := by
    apply Set.disjoint_left.mpr
    intro Y in_cone hY
    have same : Y = X := clear ⟨in_cone, hY.1⟩
    exact hY.2 (by simpa [same] using rpos)
  obtain ⟨f, smooth_f, fpos, f_late, f_early⟩ :=
    separating_radius late_compact remote_compact origin remote_clear
  let w : Space → ℝ := capWeight d₀ inner outer
  have wb : ∀ d, w d ∈ Icc (0 : ℝ) 1 := capWeight_bounds d₀ inner outer
  have wc : Continuous w := by unfold w capWeight; fun_prop
  let g (d : Space) : ℝ := 1/max (height d) c₀
  have denominator (d : Space) : 0 < max (height d) c₀ :=
    cpos.trans_le (le_max_right _ _)
  have gpos (d : Space) : 0 < g d := one_div_pos.mpr (denominator d)
  have gc : Continuous g := continuous_const.div
    (height.continuous.max continuous_const) (fun d => (denominator d).ne')
  have g_plane {d : Space} (near : dist d d₀ < outer) : g d = 1/height d := by
    simp only [g, max_eq_left (height_positive near)]
  have height_rep (Y : Space) : height Y = ‖Y‖*height (radialDirection Y) := by
    conv_lhs => rw [radialDirection_rep Y]
    simp only [map_smul, smul_eq_mul]
  have g_late {Y : Space} (hY : Y ∈ S) (different : Y ≠ X)
      (near : dist (radialDirection Y) d₀ < outer) : ‖Y‖ < g (radialDirection Y) := by
    rw [g_plane near]
    apply (lt_div_iff₀ (cpos.trans_le (height_positive near))).mpr
    rw [←height_rep]
    exact late_cap Y hY different (near.trans_le (min_le_left _ _))
  have g_early {Y : Space} (hY : Y ∈ T) (different : Y ≠ X)
      (near : dist (radialDirection Y) d₀ < outer) : g (radialDirection Y) < ‖Y‖ := by
    rw [g_plane near]
    apply (div_lt_iff₀ (cpos.trans_le (height_positive near))).mpr
    rw [←height_rep]
    exact early_cap Y hY different (near.trans_le (min_le_left _ _))
  let ρ (d : Space) : ℝ := (1-w d)*f d+w d*g d
  have ρcont : Continuous ρ :=
    (continuous_const.sub wc).mul smooth_f.continuous |>.add (wc.mul gc)
  have ρpos (d : Space) : 0 < ρ d := by
    by_cases zero : w d = 0
    · simpa [ρ, zero] using fpos d
    · have wp : 0 < w d := lt_of_le_of_ne (wb d).1 (Ne.symm zero)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (wb d).2) (fpos d).le) (mul_pos wp (gpos d))
  have ρplane {d : Space} (near : dist d d₀ ≤ inner) : ρ d = 1/height d := by
    have one : w d = 1 := capWeight_inner d₀ gap near
    simpa only [ρ, one, sub_self, zero_mul, one_mul, zero_add] using
      g_plane (near.trans_lt gap)
  have ρlate {Y : Space} (hY : Y ∈ S) (different : Y ≠ X) :
      ‖Y‖ < ρ (radialDirection Y) := by
    let d := radialDirection Y
    change ‖Y‖ < ρ d
    have flo : ‖Y‖ < f d := f_late d Y hY (radialDirection_rep Y)
    by_cases zero : w d = 0
    · simpa [ρ, zero] using flo
    · have wp : 0 < w d := lt_of_le_of_ne (wb d).1 (Ne.symm zero)
      have glo := g_late hY different (capWeight_support d₀ gap wp)
      calc
        ‖Y‖ = (1-w d)*‖Y‖+w d*‖Y‖ := by ring
        _ < (1-w d)*f d+w d*g d := add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left flo.le (sub_nonneg.mpr (wb d).2))
          (mul_lt_mul_of_pos_left glo wp)
  have ρearly {Y : Space} (hY : Y ∈ T) (different : Y ≠ X) :
      ρ (radialDirection Y) < ‖Y‖ := by
    let d := radialDirection Y
    change ρ d < ‖Y‖
    by_cases local_mem : Y ∈ ball X r
    · have near : dist d d₀ < inner := crossing_near local_mem
      have one : w d = 1 := capWeight_inner d₀ gap near.le
      simpa only [ρ, one, sub_self, zero_mul, one_mul, zero_add] using
        g_early hY different (near.trans gap)
    · have fhi : f d < ‖Y‖ := f_early d Y ⟨hY, local_mem⟩ (radialDirection_rep Y)
      by_cases zero : w d = 0
      · simpa [ρ, zero] using fhi
      · have wp : 0 < w d := lt_of_le_of_ne (wb d).1 (Ne.symm zero)
        have ghi := g_early hY different (capWeight_support d₀ gap wp)
        calc
          ρ d < (1-w d)*‖Y‖+w d*‖Y‖ := add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left fhi.le (sub_nonneg.mpr (wb d).2))
            (mul_lt_mul_of_pos_left ghi wp)
          _ = ‖Y‖ := by ring
  have dir_smul {c : ℝ} (positive : 0 < c) (Y : Space) :
      radialDirection (c • Y) = radialDirection Y :=
    positive_ray_direction positive Y
  let H : Space ≃ₜ Space := {
    toFun := fun Y => (ρ (radialDirection Y))⁻¹ • Y
    invFun := fun Y => ρ (radialDirection Y) • Y
    left_inv := fun Y => by
      dsimp only
      rw [dir_smul (inv_pos.mpr (ρpos _)), smul_inv_smul₀ (ρpos _).ne']
    right_inv := fun Y => by
      dsimp only
      rw [dir_smul (ρpos _), inv_smul_smul₀ (ρpos _).ne']
    continuous_toFun := continuous_radial_scale _ (ρcont.inv₀ (fun d => (ρpos d).ne'))
    continuous_invFun := continuous_radial_scale _ ρcont }
  have value (Y : Space) : ‖H Y‖ = ‖Y‖/ρ (radialDirection Y) := by
    change ‖(ρ (radialDirection Y))⁻¹ • Y‖ = _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (ρpos _).le, div_eq_inv_mul]
  have flat (Y : Space) (near : dist (radialDirection Y) d₀ ≤ inner) :
      ‖H Y‖ = height Y := by
    rw [value, ρplane near]
    simp only [div_eq_mul_inv, one_mul, inv_inv]
    exact (height_rep Y).symm
  refine ⟨ρ, H, inner, inner_positive, ρcont, ρpos, fun _ => rfl,
    ?_, ?_, ?_, ?_, flat, ?_⟩
  · change (ρ (radialDirection (0 : Space)))⁻¹ • (0 : Space) = 0
    exact smul_zero _
  · intro Y hY
    rw [mem_ball_zero_iff, value, div_lt_one (ρpos _)]
    exact ρlate hY.1 hY.2
  · intro Y hY hit
    have small := mem_closedBall_zero_iff.mp hit
    rw [value, div_le_one (ρpos _)] at small
    exact (not_lt_of_ge small) (ρearly hY.1 hY.2)
  · exact (flat X (by simpa [d₀] using inner_positive.le)).trans at_crossing
  · intro Y c positive
    change (ρ (radialDirection (c • Y)))⁻¹ • (c • Y) = _
    rw [dir_smul positive, smul_comm]
    rfl

private theorem axial_height_multiple (height : Space →L[ℝ] ℝ)
    {X Y : Space} (at_crossing : height X = 1)
    (on_ray : Y = ‖Y‖ • radialDirection X) :
    0 ≤ height Y ∧ Y = height Y • X := by
  have multiple : Y = (‖Y‖*‖X‖⁻¹) • X := by
    simpa only [radialDirection, smul_smul] using on_ray
  have coefficient : height Y = ‖Y‖*‖X‖⁻¹ := by
    simpa only [map_smul, smul_eq_mul, at_crossing, mul_one] using congrArg height multiple
  refine ⟨?_, ?_⟩
  · rw [coefficient]
    positivity
  · rw [coefficient]
    exact multiple

/-- Cone clearance forces every other early point on the crossing ray to
have height above one. -/
theorem early_axial_height_of_cone_clearance
    {S T : Set Space} {X : Space} (late_crossing : X ∈ S)
    (height : Space →L[ℝ] ℝ) (at_crossing : height X = 1)
    (clear : radial S ∩ T ⊆ {X}) {Y : Space} (early : Y ∈ T)
    (different : Y ≠ X) (on_ray : Y = ‖Y‖ • radialDirection X) :
    1 < height Y := by
  obtain ⟨nonnegative, multiple⟩ := axial_height_multiple height at_crossing on_ray
  by_contra low
  have in_cone : Y ∈ radial S :=
    ⟨(height Y, X), ⟨⟨nonnegative, le_of_not_gt low⟩, late_crossing⟩, multiple.symm⟩
  exact different (clear ⟨in_cone, early⟩)

/-- The straight outgoing early return segment excludes late points at or
beyond the crossing on that ray. -/
theorem late_axial_height_of_cone_clearance
    {S T : Set Space} {X : Space}
    (height : Space →L[ℝ] ℝ) (at_crossing : height X = 1)
    (clear : radial S ∩ T ⊆ {X}) {κ : ℝ} (positive : 0 < κ)
    (outgoing : ∀ s ∈ Ioo (1 : ℝ) (1+κ), s • X ∈ T)
    {Y : Space} (late : Y ∈ S) (different : Y ≠ X)
    (on_ray : Y = ‖Y‖ • radialDirection X) : height Y < 1 := by
  obtain ⟨_, multiple⟩ := axial_height_multiple height at_crossing on_ray
  by_contra high
  have strict : 1 < height Y := by
    apply lt_of_le_of_ne (le_of_not_gt high)
    intro equal
    exact different (by simpa only [←equal, one_smul] using multiple)
  obtain ⟨s, above, below⟩ := exists_between
    (lt_min strict (show (1 : ℝ) < 1+κ by linarith))
  have scalar_positive : 0 < height Y := zero_lt_one.trans strict
  have in_cone : s • X ∈ radial S := by
    refine ⟨(s/height Y, Y), ⟨⟨div_nonneg (zero_lt_one.trans above).le
      scalar_positive.le, (div_le_one scalar_positive).mpr
        (below.trans_le (min_le_left _ _)).le⟩, late⟩, ?_⟩
    change (s/height Y) • Y = s • X
    calc
      (s/height Y) • Y = (s/height Y) • (height Y • X) :=
        congrArg ((s/height Y) • ·) multiple
      _ = s • X := by rw [smul_smul, div_mul_cancel₀ _ scalar_positive.ne']
  have same : s • X = X := clear
    ⟨in_cone, outgoing s ⟨above, below.trans_le (min_le_right _ _)⟩⟩
  have impossible : s = 1 := by
    simpa only [map_smul, smul_eq_mul, at_crossing, mul_one] using congrArg height same
  exact above.ne' impossible

/-- A prescribed flat separator now follows from the actual local crossing
geometry: local pieces lie on their respective sides of the plane, and the
early return contains a short outward segment.  Axial order and the angular
cap bounds are derived, rather than supplied as separator assumptions. -/
theorem shared_point_separator_from_crossing_geometry
    {S T U : Set Space} (late_compact : IsCompact S) (early_compact : IsCompact T)
    (origin : (0 : Space) ∈ S) {X : Space} (late_crossing : X ∈ S)
    (height : Space →L[ℝ] ℝ) (at_crossing : height X = 1)
    (clear : radial S ∩ T ⊆ {X})
    (openU : IsOpen U) (crossing_inU : X ∈ U)
    (late_local : ∀ Y ∈ S ∩ U, Y ≠ X → height Y < 1)
    (early_local : ∀ Y ∈ T ∩ U, Y ≠ X → 1 < height Y)
    {κ : ℝ} (positive : 0 < κ)
    (outgoing : ∀ s ∈ Ioo (1 : ℝ) (1+κ), s • X ∈ T) :
    ∃ (H : Space ≃ₜ Space) (r : ℝ), 0 < r ∧ H 0 = 0 ∧
      MapsTo H (S \ {X}) (ball 0 1) ∧
      MapsTo H (T \ {X}) (closedBall 0 1)ᶜ ∧ ‖H X‖ = 1 ∧
      (∀ Y ∈ ball X r, ‖H Y‖ = height Y) ∧
      ∀ Y (c : ℝ), 0 < c → H (c • Y) = c • H Y := by
  have late_axis : ∀ Y ∈ S, Y ≠ X → Y = ‖Y‖ • radialDirection X → height Y-1 < 0 := by
    intro Y hY different equation
    have below := late_axial_height_of_cone_clearance height at_crossing clear
      positive outgoing hY different equation
    linarith
  obtain ⟨late_radius, late_positive, late_cap⟩ := angular_height_of_local_and_axial
    late_compact openU crossing_inU (fun Y => height Y-1)
    (height.continuous.sub continuous_const)
    (fun Y hY different => by have below := late_local Y hY different; linarith) late_axis
  have early_axis : ∀ Y ∈ T, Y ≠ X → Y = ‖Y‖ • radialDirection X → 1-height Y < 0 := by
    intro Y hY different equation
    have above := early_axial_height_of_cone_clearance late_crossing height at_crossing
      clear hY different equation
    linarith
  obtain ⟨early_radius, early_positive, early_cap⟩ := angular_height_of_local_and_axial
    early_compact openU crossing_inU (fun Y => 1-height Y)
    (continuous_const.sub height.continuous)
    (fun Y hY different => by have above := early_local Y hY different; linarith) early_axis
  obtain ⟨ρ, H, inner, inner_positive, _, _, _, at_origin, late_inside, early_outside,
    on_sphere, flat, radial⟩ := shared_point_separator_of_cap late_compact early_compact
      origin late_crossing height at_crossing clear (lt_min late_positive early_positive)
      (fun Y hY different near => by
        have below := late_cap Y hY different (near.trans_le (min_le_left _ _)); linarith)
      (fun Y hY different near => by
        have above := early_cap Y hY different (near.trans_le (min_le_right _ _)); linarith)
  have nonzero : X ≠ 0 := by
    intro zero
    simp [zero] at at_crossing
  obtain ⟨r, rpos, near⟩ := Metric.continuousAt_iff.mp (radialDirection_continuousAt nonzero)
    inner inner_positive
  exact ⟨H, r, rpos, at_origin, late_inside, early_outside, on_sphere,
    fun Y hY => flat Y (near hY).le, radial⟩

/-- A thin shell about the separating sphere sees only the chosen crossing
neighborhood.  Compact remote pieces have a uniform positive gap from the
sphere, even though the complete traces meet it at the shared point. -/
theorem separator_shell_is_local
    {S T U : Set Space} (late_compact : IsCompact S) (early_compact : IsCompact T)
    {X : Space} (openU : IsOpen U) (crossing_inU : X ∈ U)
    (H : Space ≃ₜ Space)
    (late_inside : MapsTo H (S \ {X}) (ball 0 1))
    (early_outside : MapsTo H (T \ {X}) (closedBall 0 1)ᶜ) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ Y ∈ S ∪ T, |‖H Y‖-1| < ε → Y ∈ U := by
  let remote : Set Space := (S ∪ T) \ U
  have compact : IsCompact remote := (late_compact.union early_compact).diff openU
  let gap (Y : Space) : ℝ := |‖H Y‖-1|
  have continuous : Continuous gap := (H.continuous.norm.sub continuous_const).abs
  have away : (0 : ℝ) ∉ gap '' remote := by
    rintro ⟨Y, hY, zero⟩
    have different : Y ≠ X := fun same => hY.2 (same.symm ▸ crossing_inU)
    have on_sphere : ‖H Y‖ = 1 := by
      have difference : ‖H Y‖-1 = 0 := abs_eq_zero.mp zero
      linarith
    rcases hY.1 with late | early
    · have below := mem_ball_zero_iff.mp (late_inside ⟨late, different⟩)
      exact below.ne on_sphere
    · exact early_outside ⟨early, different⟩ (mem_closedBall_zero_iff.mpr on_sphere.le)
  obtain ⟨e, positive, nearby⟩ := Metric.mem_nhds_iff.mp
    ((compact.image continuous).isClosed.isOpen_compl.mem_nhds away)
  refine ⟨min e (1/2), ⟨lt_min positive (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro Y hY close
  by_contra outside
  have gap_near : gap Y ∈ ball (0 : ℝ) e := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, gap, abs_abs] using
      close.trans_le (min_le_left e (1/2))
  exact nearby gap_near ⟨Y, ⟨hY, outside⟩, rfl⟩

end
end Trefoil.FixedReturn
