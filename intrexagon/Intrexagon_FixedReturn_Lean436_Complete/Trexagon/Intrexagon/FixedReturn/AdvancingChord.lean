import Trefoil.Statement
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.Order.OrderClosed

/-!
# The advancing chord in a height graph

The curve agrees with the straight chord from `g c` to `g d` before height
`d`, and with the original graph after that height.  The divided difference
`dslope` removes the apparent singularity when `d = c`.  On the actual source
window, the zero cut is exactly the original curve.
-/

namespace Trefoil.FixedReturn

open Set
open scoped Topology

noncomputable section

/-- Replace the prefix ending at `d` by its chord.  At the zero cut, the only
point of the chord branch in the source window is its fixed first endpoint. -/
def advancingChord (g : ℝ → Space) (c d x : ℝ) : Space :=
  if x ≤ d then g c + (x - c) • dslope g c d else g x

@[simp] theorem advancingChord_first (g : ℝ → Space) (c d : ℝ) :
    advancingChord g c d c = g c := by
  by_cases h : c ≤ d <;> simp [advancingChord, h]

@[simp] theorem advancingChord_cut (g : ℝ → Space) (c d : ℝ) :
    advancingChord g c d d = g d := by
  simp [advancingChord, sub_smul_dslope]

theorem advancingChord_after_cut (g : ℝ → Space) (c : ℝ) {d x : ℝ}
    (dx : d ≤ x) : advancingChord g c d x = g x := by
  rcases dx.eq_or_lt with eq | lt
  · subst x
    exact advancingChord_cut g c d
  · simp [advancingChord, not_le_of_gt lt]

/-- A zero-length replacement leaves every point of the source window fixed. -/
theorem advancingChord_zero_cut (g : ℝ → Space) {c x : ℝ} (cx : c ≤ x) :
    advancingChord g c c x = g x :=
  advancingChord_after_cut g c cx

/-- Both endpoints of the full window stay fixed throughout the family. -/
theorem advancingChord_endpoints (g : ℝ → Space) {c d e : ℝ} (de : d ≤ e) :
    advancingChord g c d c = g c ∧ advancingChord g c d e = g e :=
  ⟨advancingChord_first g c d, advancingChord_after_cut g c de⟩

/-- On the replaced prefix, this is the literal straight chord with its height
parameter, including the degenerate case `d = c`. -/
theorem advancingChord_on_prefix (g : ℝ → Space) {c d x : ℝ}
    (cx : c ≤ x) (xd : x ≤ d) :
    advancingChord g c d x = edge (g c) (g d) ((x - c) / (d - c)) := by
  by_cases dc : d = c
  · have xc : x = c := le_antisymm (dc ▸ xd) cx
    subst d
    subst x
    simp [advancingChord, edge]
  · rw [advancingChord, ite_eq_left xd, dslope_of_ne g dc]
    unfold slope edge
    simp only [vsub_eq_sub]
    rw [div_eq_mul_inv, smul_smul, smul_sub]
    module

/-- The divided-difference definition agrees with the usual piecewise chord
formula everywhere on a valid source window. -/
theorem advancingChord_eq_formula (g : ℝ → Space) {c d x : ℝ} (cx : c ≤ x) :
    advancingChord g c d x =
      if x ≤ d then edge (g c) (g d) ((x - c) / (d - c)) else g x := by
  by_cases xd : x ≤ d
  · rw [ite_eq_left xd]
    exact advancingChord_on_prefix g cx xd
  · simp [advancingChord, xd]

private theorem dslope_continuousOn_window {g : ℝ → Space} {c e : ℝ}
    (cg : ContinuousOn g (Icc c e)) (dg : DifferentiableAt ℝ g c) :
    ContinuousOn (dslope g c) (Icc c e) := by
  intro d hd
  by_cases same : d = c
  · subst d
    exact (continuousAt_dslope_same.mpr dg).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne same).mpr (cg d hd)

/-- Joint continuity in the advancing endpoint and the source/height variable.
Only continuity on the window and differentiability at its fixed first
endpoint are required; continuity of the family is a conclusion. -/
theorem advancingChord_joint_continuous {g : ℝ → Space} {c e : ℝ}
    (cg : ContinuousOn g (Icc c e)) (dg : DifferentiableAt ℝ g c) :
    Continuous (fun z : Icc c e × Icc c e => advancingChord g c z.1 z.2) := by
  have cs : Continuous (fun d : Icc c e => dslope g c d) :=
    continuousOn_iff_continuous_domRestrict.mp (dslope_continuousOn_window cg dg)
  have original : Continuous (fun x : Icc c e => g x) :=
    continuousOn_iff_continuous_domRestrict.mp cg
  have chord : Continuous (fun z : Icc c e × Icc c e =>
      g c + ((z.2 : ℝ) - c) • dslope g c z.1) :=
    continuous_const.add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).smul
        (cs.comp continuous_fst))
  apply chord.if_le (original.comp continuous_snd)
    (continuous_subtype_val.comp continuous_snd)
    (continuous_subtype_val.comp continuous_fst)
  intro z same
  change (z.2 : ℝ) = (z.1 : ℝ) at same
  change g c + ((z.2 : ℝ) - c) • dslope g c z.1 = g z.2
  rw [same, sub_smul_dslope]
  simp

/-- The advancing chord has exactly the original height coordinate. -/
theorem advancingChord_height (g : ℝ → Space) (p : Space →L[ℝ] ℝ)
    {c d e x : ℝ} (cd : c ≤ d) (de : d ≤ e) (hx : x ∈ Icc c e)
    (height : ∀ y ∈ Icc c e, p (g y) = y) :
    p (advancingChord g c d x) = x := by
  by_cases xd : x ≤ d
  · rw [advancingChord_on_prefix g hx.1 xd]
    have hc := height c ⟨le_rfl, cd.trans de⟩
    have hd := height d ⟨cd, de⟩
    by_cases dc : d = c
    · have xc : x = c := le_antisymm (dc ▸ xd) hx.1
      subst d
      subst x
      simp [edge, hc]
    · simp only [edge, map_add, map_smul, smul_eq_mul, hc, hd]
      field_simp [sub_ne_zero.mpr dc]
      ring
  · simpa [advancingChord, xd] using height x hx

/-- Strict height order is preserved, so the moving graph has no self-crossing. -/
theorem advancingChord_height_strictMono (g : ℝ → Space) (p : Space →L[ℝ] ℝ)
    {c d e : ℝ} (cd : c ≤ d) (de : d ≤ e)
    (height : ∀ y ∈ Icc c e, p (g y) = y) :
    StrictMonoOn (p ∘ advancingChord g c d) (Icc c e) := by
  intro x hx y hy xy
  change p (advancingChord g c d x) < p (advancingChord g c d y)
  rw [advancingChord_height g p cd de hx height,
    advancingChord_height g p cd de hy height]
  exact xy

theorem advancingChord_injOn (g : ℝ → Space) (p : Space →L[ℝ] ℝ)
    {c d e : ℝ} (cd : c ≤ d) (de : d ≤ e)
    (height : ∀ y ∈ Icc c e, p (g y) = y) :
    InjOn (advancingChord g c d) (Icc c e) := by
  intro x hx y hy eq
  have h := congrArg p eq
  simpa only [advancingChord_height g p cd de hx height,
    advancingChord_height g p cd de hy height] using h

private theorem chord_fraction_mem {c x d : ℝ} (cx : c ≤ x) (xd : x ≤ d) :
    (x - c) / (d - c) ∈ Icc (0 : ℝ) 1 := by
  by_cases dc : d = c
  · have xc : x = c := le_antisymm (dc ▸ xd) cx
    simp [dc, xc]
  · have positive : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne (cx.trans xd) (Ne.symm dc))
    exact ⟨div_nonneg (sub_nonneg.mpr cx) positive.le,
      (div_le_one positive).mpr (sub_le_sub_right xd c)⟩

/-- The new trace is exactly the inserted chord followed by the retained
original suffix.  This is also valid for the zero cut. -/
theorem advancingChord_image (g : ℝ → Space) {c d e : ℝ}
    (cd : c ≤ d) (de : d ≤ e) :
    advancingChord g c d '' Icc c e =
      edge (g c) (g d) '' Icc (0 : ℝ) 1 ∪ g '' Icc d e := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases xd : x ≤ d
    · left
      exact ⟨(x - c) / (d - c), chord_fraction_mem hx.1 xd,
        (advancingChord_on_prefix g hx.1 xd).symm⟩
    · right
      exact ⟨x, ⟨(lt_of_not_ge xd).le, hx.2⟩, by simp [advancingChord, xd]⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩)
    · let x := c + u * (d - c)
      have cx : c ≤ x := by
        dsimp [x]
        exact le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr cd))
      have xd : x ≤ d := by
        dsimp [x]
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr cd)]
      refine ⟨x, ⟨cx, xd.trans de⟩, ?_⟩
      rw [advancingChord, ite_eq_left xd]
      have offset : x - c = u * (d - c) := by dsimp [x]; ring
      rw [offset, mul_smul, sub_smul_dslope]
      unfold edge
      module
    · exact ⟨x, ⟨cd.trans hx.1, hx.2⟩, advancingChord_after_cut g c hx.1⟩

end
end Trefoil.FixedReturn
