import TrexagonCompat
import SplitBandTwist
import KnotAffineTransport
import StationaryWallComparison

namespace Trefoil.SplitBand
open Set Planar
noncomputable section

noncomputable def stationaryRibbon (a b c : ℝ) (hand : Bool) (p : Time × Time) : Space :=
  rail a b (c * (2 * (p.2 : ℝ) - 1)) p.1 hand

private theorem width_bound (c : ℝ) (u : Time) :
    (c * (2 * (u : ℝ) - 1)) ^ 2 ≤ c ^ 2 := by
  have h : (2 * (u : ℝ) - 1) ^ 2 ≤ 1 := by
    nlinarith [u.property.1, u.property.2]
  simpa only [mul_pow, mul_one] using! mul_le_mul_of_nonneg_left h (sq_nonneg c)

theorem ribbon_level {a b c : ℝ} (ab : a ≤ b) (cw : c ^ 2 ≤ a)
    (hand : Bool) (p : Time × Time) :
    radialLevel (stationaryRibbon a b c hand p) = a + (b - a) * (p.1 : ℝ) := by
  apply rail_level
  exact (width_bound c p.2).trans
    (cw.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab) p.1.property.1)))

theorem ribbon_continuous (a b c : ℝ) (hand : Bool) : Continuous (stationaryRibbon a b c hand) := by
  unfold stationaryRibbon rail
  apply continuous_pack
  · fun_prop
  · cases hand <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem ribbon_isEmbedding {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a) (cn : c ≠ 0)
    (hand : Bool) : Topology.IsEmbedding (stationaryRibbon a b c hand) := by
  apply (ribbon_continuous a b c hand).isClosedEmbedding _ |>.isEmbedding
  intro p q same
  have level := congrArg radialLevel same
  rw [ribbon_level ab.le cw, ribbon_level ab.le cw] at level
  have first : p.1 = q.1 := Subtype.ext (by nlinarith [sub_pos.mpr ab])
  have sideEq := congrArg side same
  simp only [stationaryRibbon, rail, side_pack, first] at sideEq
  have widths := mul_right_cancel₀ (Complex.exp_ne_zero _) sideEq
  have widths' := Complex.ofReal_injective widths
  have second : p.2 = q.2 := by
    apply Subtype.ext
    have h := mul_left_cancel₀ cn widths'
    linarith
  exact Prod.ext first second

theorem ribbon_long_boundary (a b c : ℝ) (hand : Bool) :
    range (fun t : Time => stationaryRibbon a b c hand (t, 0)) ∪
      range (fun t : Time => stationaryRibbon a b c hand (t, 1)) = halfTwistRails a b c hand := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨t, t.property, Or.inr (by simp [stationaryRibbon])⟩
    · exact ⟨t, t.property, Or.inl (by norm_num [stationaryRibbon])⟩
  · rintro ⟨t, ht, h | h⟩
    · exact Or.inr ⟨⟨t, ht⟩, by simpa [stationaryRibbon, show (2:ℝ)-1=1 by norm_num] using! h.symm⟩
    · exact Or.inl ⟨⟨t, ht⟩, by simpa [stationaryRibbon, show (2:ℝ)-1=1 by norm_num] using! h.symm⟩

theorem ribbon_level_section {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a)
    (hand : Bool) (t : Time) :
    {x : Space | radialLevel x = a + (b - a) * (t : ℝ)} ∩ range (stationaryRibbon a b c hand) =
      range (fun u : Time => stationaryRibbon a b c hand (t, u)) := by
  ext x
  constructor
  · rintro ⟨hx, p, rfl⟩
    change radialLevel (stationaryRibbon a b c hand p) = a + (b - a) * (t : ℝ) at hx
    rw [ribbon_level ab.le cw] at hx
    have same : p.1 = t := Subtype.ext (by nlinarith [sub_pos.mpr ab])
    exact ⟨p.2, by rw [← same]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨ribbon_level ab.le cw hand (t, u), mem_range_self (t, u)⟩

theorem radialLevel_eq_norm_sq (x : Space) : radialLevel x = ‖x‖ ^ 2 := by
  rw [radialLevel, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, side_re, side_im,
    PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ring

theorem ribbon_sphere_section {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a)
    (hand : Bool) (t : Time) :
    Metric.sphere (0 : Space) (Real.sqrt (a + (b - a) * (t : ℝ))) ∩
      range (stationaryRibbon a b c hand) =
      range (fun u : Time => stationaryRibbon a b c hand (t, u)) := by
  have nonnegative : 0 ≤ a + (b - a) * (t : ℝ) :=
    (sq_nonneg c).trans (cw.trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab.le) t.property.1)))
  have sphere_eq : Metric.sphere (0 : Space) (Real.sqrt (a + (b - a) * (t : ℝ))) =
      {x : Space | radialLevel x = a + (b - a) * (t : ℝ)} := by
    ext x
    rw [mem_sphere_zero_iff_norm, mem_setOf_eq, radialLevel_eq_norm_sq]
    constructor
    · intro h
      rw [h, Real.sq_sqrt nonnegative]
    · intro h
      have sq := Real.sq_sqrt nonnegative
      nlinarith [norm_nonneg x, Real.sqrt_nonneg (a + (b - a) * (t : ℝ))]
  rw [sphere_eq]
  exact ribbon_level_section ab cw hand t

theorem ribbon_section_isEmbedding {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a)
    (cn : c ≠ 0) (hand : Bool) (t : Time) :
    Topology.IsEmbedding (fun u : Time => stationaryRibbon a b c hand (t, u)) := by
  apply ((ribbon_continuous a b c hand).comp
    (continuous_const.prodMk continuous_id)).isClosedEmbedding _ |>.isEmbedding
  intro u v h
  exact congrArg Prod.snd ((ribbon_isEmbedding ab cw cn hand).injective h)

theorem actual_ribbon_sphere_section {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a)
    (H : Space ≃ₜ Space) (B : Time × Time → Space) (hand : Bool)
    (whole : ∀ p, H (B p) = stationaryRibbon a b c hand p) (t : Time) :
    H ⁻¹' Metric.sphere (0 : Space) (Real.sqrt (a + (b - a) * (t : ℝ))) ∩ range B =
      range (fun u : Time => B (t, u)) := by
  ext x
  constructor
  · rintro ⟨hx, p, rfl⟩
    have hit : stationaryRibbon a b c hand p ∈
        Metric.sphere (0 : Space) (Real.sqrt (a + (b - a) * (t : ℝ))) ∩
          range (stationaryRibbon a b c hand) := by
      exact ⟨whole p ▸ hx, mem_range_self p⟩
    rw [ribbon_sphere_section ab cw hand t] at hit
    obtain ⟨u, eq⟩ := hit
    exact ⟨u, H.injective ((whole (t, u)).trans (eq.trans (whole p).symm))⟩
  · rintro ⟨u, rfl⟩
    have hit : stationaryRibbon a b c hand (t, u) ∈
        Metric.sphere (0 : Space) (Real.sqrt (a + (b - a) * (t : ℝ))) ∩
          range (stationaryRibbon a b c hand) := by
      rw [ribbon_sphere_section ab cw hand t]
      exact mem_range_self u
    refine ⟨?_, mem_range_self (t, u)⟩
    change H (B (t, u)) ∈ Metric.sphere (0 : Space)
      (Real.sqrt (a + (b - a) * (t : ℝ)))
    rw [whole]
    exact hit.1

theorem twist_swaps_ribbon {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a)
    (p : Time × Time) :
    twist a b 1 (stationaryRibbon a b c false p) = stationaryRibbon a b c true p :=
  twist_swaps_rails a b _ p.1 ab ((width_bound c p.2).trans cw) p.1.property

theorem ribbon_short_edges {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a) (u : Time) :
    stationaryRibbon a b c false (0, u) = stationaryRibbon a b c true (0, u) ∧
      stationaryRibbon a b c false (1, u) = stationaryRibbon a b c true (1, u) := by
  constructor
  · have eq := twist_swaps_ribbon ab cw (0, u)
    rw [twist_full_near a b ab (by simpa using! (ribbon_level ab.le cw false (0, u)).le)] at eq
    exact eq
  · have eq := twist_swaps_ribbon ab cw (1, u)
    rw [twist_far a b 1 ab (by have h := ribbon_level ab.le cw false (1, u); simp at h; exact h.ge)] at eq
    exact eq

theorem crossing_switch_in_coordinates {S T outside : Set Space} {a b c : ℝ}
    (H : Space ≃ₜ Space) (ab : a < b) (cw : c ^ 2 ≤ a)
    (clear : ∀ x ∈ outside, radialLevel x ≤ a ∨ b ≤ radialLevel x)
    (left : H '' S = outside ∪ halfTwistRails a b c false)
    (right : H '' T = outside ∪ halfTwistRails a b c true) : AmbientIsotopic S T := by
  have iso := crossing_switch_on_split_band_collar ab cw outside clear
  rw [← left, ← right] at iso
  simpa [image_image, Function.comp_def] using!
    iso.conjugate H.symm

noncomputable def longBoundary (B : Time × Time → Space) : Set Space :=
  range (fun t : Time => B (t, 0)) ∪ range (fun t : Time => B (t, 1))

theorem actual_ribbon_boundary {a b c : ℝ} (H : Space ≃ₜ Space)
    (B : Time × Time → Space) (hand : Bool)
    (whole : ∀ p, H (B p) = stationaryRibbon a b c hand p) :
    H '' longBoundary B = halfTwistRails a b c hand := by
  rw [longBoundary, image_union, ← range_comp, ← range_comp]
  simp only [Function.comp_def, whole]
  exact ribbon_long_boundary a b c hand

theorem actual_ribbon_common_attachments {a b c : ℝ} (ab : a < b) (cw : c ^ 2 ≤ a)
    (H : Space ≃ₜ Space) (minus plus : Time × Time → Space)
    (first : ∀ p, H (minus p) = stationaryRibbon a b c false p)
    (second : ∀ p, H (plus p) = stationaryRibbon a b c true p) (u : Time) :
    minus (0, u) = plus (0, u) ∧ minus (1, u) = plus (1, u) := by
  constructor
  · apply H.injective
    rw [first, second]
    exact (ribbon_short_edges ab cw u).1
  · apply H.injective
    rw [first, second]
    exact (ribbon_short_edges ab cw u).2

theorem crossing_switch_of_whole_ribbons {S T outside : Set Space} {a b c : ℝ}
    (H : Space ≃ₜ Space) (ab : a < b) (cw : c ^ 2 ≤ a)
    (minus plus : Time × Time → Space)
    (first : ∀ p, H (minus p) = stationaryRibbon a b c false p)
    (second : ∀ p, H (plus p) = stationaryRibbon a b c true p)
    (clear : ∀ x ∈ outside, radialLevel (H x) ≤ a ∨ b ≤ radialLevel (H x))
    (left : S = outside ∪ longBoundary minus)
    (right : T = outside ∪ longBoundary plus) : AmbientIsotopic S T := by
  apply crossing_switch_in_coordinates H ab cw (outside := H '' outside)
  · rintro _ ⟨x, hx, rfl⟩
    exact clear x hx
  · rw [left, image_union, actual_ribbon_boundary H minus false first]
  · rw [right, image_union, actual_ribbon_boundary H plus true second]

end
end Trefoil.SplitBand

namespace Trefoil.OneHole.Extraction.StationaryWall
open Set SplitBand

theorem endpoint_comparison_of_band_collars {n : ℕ} {A B : Set Space}
    (resolve : (Fin n → Bool) → Set Space) (left right accessible : Fin n → Bool)
    (L : AmbientIsotopic A (resolve left)) (R : AmbientIsotopic B (resolve right))
    (collar : ∀ (i : Fin n) (u v : Fin n → Bool), u i ≠ v i →
      (∀ j, j ≠ i → u j = v j) →
      (∀ j, u j ≠ accessible j → j ≠ i → i.val < j.val) →
      ∃ (H : Space ≃ₜ Space) (a b c : ℝ) (outside : Set Space),
        a < b ∧ c ^ 2 ≤ a ∧
        (∀ x ∈ outside, radialLevel x ≤ a ∨ b ≤ radialLevel x) ∧
        H '' resolve u = outside ∪ halfTwistRails a b c false ∧
        H '' resolve v = outside ∪ halfTwistRails a b c true) :
    IsUnknot A ↔ IsUnknot B := by
  apply endpoint_comparison resolve left right accessible L R
  intro i u v change off later
  obtain ⟨H, a, b, c, outside, ab, cw, clear, first, last⟩ := collar i u v change off later
  have iso := crossing_switch_in_coordinates H ab cw clear first last
  exact ⟨fun h => iso.symm.trans h, fun h => iso.trans h⟩

end Trefoil.OneHole.Extraction.StationaryWall
