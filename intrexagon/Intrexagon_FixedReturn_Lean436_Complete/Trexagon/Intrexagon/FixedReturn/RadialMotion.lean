import EndpointBall
import Trefoil.Ambient

/-!
# Ambient motion of radial graphs

The endpoint transport in `EndpointBall` is upgraded here to an ambient
isotopy.  Scaling its stereographic translation by time preserves the radius
and the pole ray.  The continuity proof includes the center, even when the
translation is unbounded as the radius tends to zero.
-/

namespace Trefoil.FixedReturn

open Set Filter Metric EndpointBall
open scoped Topology RealInnerProductSpace
open private sq invV sq_ne inv_height invert_twice shiftDir shift_zero shift_base
  inv_shift shift_cont unit move move_norm move_ray radialHomeo from EndpointBall

noncomputable section

private theorem continuous_radial_move_family {B : Type*} [TopologicalSpace B]
    (n : Radius → UnitDir) (a : B → Radius → Space)
    (cn : Continuous n) (ca : Continuous (fun z : B × Radius => a z.1 z.2))
    (orth : ∀ b r, ⟪a b r, (n r : Space)⟫ = 0) :
    Continuous (fun z : B × Space => move n (a z.1) (orth z.1) z.2) := by
  have away : ContinuousOn (fun z : B × Space => move n (a z.1) (orth z.1) z.2)
      {z | z.2 ≠ 0} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let P := {z : B × Space // z.2 ≠ 0}
    let rad (z : P) : Radius := ⟨‖z.val.2‖, norm_pos_iff.mpr z.property⟩
    have cr : Continuous rad := continuous_subtype_val.snd.norm.subtype_mk _
    have cu : Continuous (fun z : P => unit z.val.2 z.property) := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.snd.norm.inv₀
        (fun z => norm_ne_zero_iff.mpr z.property)).smul continuous_subtype_val.snd
    have cs := shift_cont (n ∘ rad) (fun z : P => a z.val.1 (rad z))
      (fun z : P => unit z.val.2 z.property) (cn.comp cr)
      (fun z => orth z.val.1 (rad z))
      (ca.comp (continuous_subtype_val.fst.prodMk cr)) cu
    apply (continuous_subtype_val.snd.norm.smul (continuous_subtype_val.comp cs)).congr
    intro z
    symm
    exact dite_eq_right z.property
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases zero : z.2 = 0
  · change Tendsto _ (𝓝 z) (𝓝 (move n (a z.1) (orth z.1) z.2))
    rw [show move n (a z.1) (orth z.1) z.2 = 0 by simp [zero, move]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [move_norm] using
      ((continuous_snd.norm : Continuous (fun w : B × Space => ‖w.2‖)).tendsto'
        z 0 (by simp [zero]))
  · exact (away z zero).continuousAt
      ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds zero)

private theorem radial_move_zero (n : Radius → UnitDir) (x : Space) :
    move n (fun _ => 0) (fun _ => by simp) x = x := by
  by_cases zero : x = 0
  · simp [zero, move]
  · rw [move, dite_eq_right zero]
    simp only [shift_zero]
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr zero) x

private theorem radial_shift_isotopy (n : Radius → UnitDir) (a : Radius → Space)
    (cn : Continuous n) (ca : Continuous a)
    (orth : ∀ r, ⟪a r, (n r : Space)⟫ = 0) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t, H t 0 = 0) ∧
      (∀ t x, ‖H t x‖ = ‖x‖) ∧
      (∀ t (r : Radius), H t ((r : ℝ) • (n r : Space)) =
        (r : ℝ) • (n r : Space)) ∧
      (∀ x, H 1 x = move n a orth x) ∧
      ∀ t (r : Radius), a r = 0 → ∀ x : UnitDir,
        H t ((r : ℝ) • (x : Space)) = (r : ℝ) • (x : Space) := by
  let A (t : Time) (r : Radius) : Space := (t : ℝ) • a r
  have ao (t : Time) (r : Radius) : ⟪A t r, (n r : Space)⟫ = 0 := by
    simp [A, real_inner_smul_left, orth]
  have ac (t : Time) : Continuous (A t) := by
    dsimp only [A]
    exact (continuous_const : Continuous (fun _ : Radius => (t : ℝ))).smul ca
  let H (t : Time) : Space ≃ₜ Space := radialHomeo n (A t) cn (ac t) (ao t)
  have joint : Continuous (fun z : Time × Radius => A z.1 z.2) :=
    (continuous_subtype_val.comp continuous_fst).smul (ca.comp continuous_snd)
  have cf := continuous_radial_move_family n A cn joint ao
  have ci := continuous_radial_move_family n (fun t r => -(A t r)) cn joint.neg
    (fun t r => by simp [ao])
  refine ⟨H, cf, ci, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change move n (A 0) (ao 0) x = x
    simpa only [A, Set.Icc.coe_zero, zero_smul] using radial_move_zero n x
  · intro t
    change move n (A t) (ao t) 0 = 0
    simp [move]
  · intro t x
    exact move_norm n (A t) (ao t) x
  · intro t r
    change move n (A t) (ao t) _ = _
    rw [move_ray, shift_base]
  · intro x
    change move n (A 1) (ao 1) x = move n a orth x
    simp only [A, Set.Icc.coe_one, one_smul]
  · intro t r zero x
    change move n (A t) (ao t) _ = _
    rw [move_ray]
    have az : A t r = 0 := by simp [A, zero]
    simp only [az, shift_zero]

/-- Two continuous radial graphs avoiding a continuous pole graph are related
by an ambient isotopy preserving every radius and fixing the pole graph.
Every sphere on which the two graphs agree is fixed throughout the motion. -/
theorem radial_graph_isotopy_moving_pole (n f g : Radius → UnitDir)
    (cn : Continuous n) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ r, (f r : Space) ≠ n r) (hg : ∀ r, (g r : Space) ≠ n r) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t, H t 0 = 0) ∧
      (∀ t x, ‖H t x‖ = ‖x‖) ∧
      (∀ t (r : Radius), H t ((r : ℝ) • (n r : Space)) =
        (r : ℝ) • (n r : Space)) ∧
      (∀ r : Radius, H 1 ((r : ℝ) • (f r : Space)) =
        (r : ℝ) • (g r : Space)) ∧
      ∀ t (r : Radius), f r = g r → ∀ x : UnitDir,
        H t ((r : ℝ) • (x : Space)) = (r : ℝ) • (x : Space) := by
  let a (r : Radius) := invV ((g r : Space) - n r) - invV ((f r : Space) - n r)
  have cont (u : Radius → UnitDir) (cu : Continuous u) (hu : ∀ r, (u r : Space) ≠ n r) :
      Continuous (fun r => invV ((u r : Space) - n r)) := by
    have c := (continuous_subtype_val.comp cu).sub (continuous_subtype_val.comp cn)
    exact ((c.inner c).inv₀ (fun r => sq_ne (sub_ne_zero.mpr (hu r)))).smul c
  have ca : Continuous a := (cont _ cg hg).sub (cont _ cf hf)
  have orth (r : Radius) : ⟪a r, (n r : Space)⟫ = 0 := by
    dsimp only [a]
    rw [inner_sub_left, inv_height (n r) _ (hg r), inv_height (n r) _ (hf r), sub_self]
  obtain ⟨H, forward, inverse, start, center, radii, poles, finish, fixed⟩ :=
    radial_shift_isotopy n a cn ca orth
  refine ⟨H, forward, inverse, start, center, radii, poles, ?_, ?_⟩
  · intro r
    rw [finish, move_ray]
    congr 1
    obtain ⟨nz, eq⟩ := inv_shift (n r) (f r) (orth r) (hf r)
    have eq' : invV (((shiftDir (n r) (a r) (orth r) (f r)) : Space) - n r) =
        invV ((g r : Space) - n r) := by
      rw [eq]
      dsimp [a]
      abel
    exact sub_left_inj.mp (by
      simpa only [invert_twice (sub_ne_zero.mpr nz), invert_twice (sub_ne_zero.mpr (hg r))]
        using congrArg invV eq')
  · intro t r same x
    exact fixed t r (by simp [a, same]) x

/-- The fixed-pole form fixes the return ray throughout the motion. -/
theorem radial_graph_isotopy (q : UnitDir) (f g : Radius → UnitDir)
    (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ r, (f r : Space) ≠ q) (hg : ∀ r, (g r : Space) ≠ q) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t, H t 0 = 0) ∧
      (∀ t x, ‖H t x‖ = ‖x‖) ∧
      (∀ t (r : Radius), H t ((r : ℝ) • (q : Space)) = (r : ℝ) • (q : Space)) ∧
      (∀ r : Radius, H 1 ((r : ℝ) • (f r : Space)) = (r : ℝ) • (g r : Space)) ∧
      ∀ t (r : Radius), f r = g r → ∀ x : UnitDir,
        H t ((r : ℝ) • (x : Space)) = (r : ℝ) • (x : Space) :=
  radial_graph_isotopy_moving_pole (fun _ => q) f g continuous_const cf cg hf hg

/-- If the radial profiles agree outside an open shell, the entire exterior
and both boundary spheres remain fixed at every time.  The lower radius may
be zero; continuity at the center does not require limiting directions. -/
theorem radial_graph_isotopy_supported (q : UnitDir) (f g : Radius → UnitDir)
    (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ r, (f r : Space) ≠ q) (hg : ∀ r, (g r : Space) ≠ q)
    (r₀ r₁ : ℝ)
    (same : ∀ r : Radius, (r : ℝ) ≤ r₀ ∨ r₁ ≤ (r : ℝ) → f r = g r) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t, H t 0 = 0) ∧
      (∀ t x, ‖H t x‖ = ‖x‖) ∧
      (∀ t (r : Radius), H t ((r : ℝ) • (q : Space)) = (r : ℝ) • (q : Space)) ∧
      (∀ r : Radius, H 1 ((r : ℝ) • (f r : Space)) = (r : ℝ) • (g r : Space)) ∧
      ∀ t x, ‖x‖ ≤ r₀ ∨ r₁ ≤ ‖x‖ → H t x = x := by
  obtain ⟨H, forward, inverse, start, center, radii, pole, finish, fixed⟩ :=
    radial_graph_isotopy q f g cf cg hf hg
  refine ⟨H, forward, inverse, start, center, radii, pole, finish, ?_⟩
  intro t x outside
  by_cases zero : x = 0
  · simpa [zero] using center t
  · let r : Radius := ⟨‖x‖, norm_pos_iff.mpr zero⟩
    have eq := fixed t r (same r outside) (unit x zero)
    have rep : (r : ℝ) • ((unit x zero) : Space) = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr zero) x
    simpa only [rep] using eq

/-- Radial profiles on a closed shell can be extended by constant endpoint
values.  Agreement at the two boundary radii makes the resulting isotopy
equal to the identity on both boundaries and outside the shell. -/
theorem radial_graph_isotopy_closed_shell (q : UnitDir) {r₀ r₁ : ℝ}
    (positive : 0 < r₀) (order : r₀ ≤ r₁)
    (f g : Icc r₀ r₁ → UnitDir) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ r, (f r : Space) ≠ q) (hg : ∀ r, (g r : Space) ≠ q)
    (ends : ∀ r : Icc r₀ r₁, (r : ℝ) = r₀ ∨ (r : ℝ) = r₁ → f r = g r) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t, H t 0 = 0) ∧
      (∀ t x, ‖H t x‖ = ‖x‖) ∧
      (∀ t (r : Radius), H t ((r : ℝ) • (q : Space)) = (r : ℝ) • (q : Space)) ∧
      (∀ r : Icc r₀ r₁, H 1 ((r : ℝ) • (f r : Space)) =
        (r : ℝ) • (g r : Space)) ∧
      ∀ t x, ‖x‖ ≤ r₀ ∨ r₁ ≤ ‖x‖ → H t x = x := by
  let clip (r : Radius) : Icc r₀ r₁ := projIcc r₀ r₁ order r
  have cc : Continuous clip := (LipschitzWith.projIcc order).continuous.comp
    continuous_subtype_val
  have same (r : Radius) (outside : (r : ℝ) ≤ r₀ ∨ r₁ ≤ (r : ℝ)) :
      f (clip r) = g (clip r) := by
    apply ends
    rcases outside with low | high
    · left
      exact congrArg Subtype.val (projIcc_of_le_left order low)
    · right
      exact congrArg Subtype.val (projIcc_of_right_le order high)
  obtain ⟨H, forward, inverse, start, center, radii, pole, finish, fixed⟩ :=
    radial_graph_isotopy_supported q (f ∘ clip) (g ∘ clip) (cf.comp cc) (cg.comp cc)
      (fun r => hf (clip r)) (fun r => hg (clip r)) r₀ r₁ same
  refine ⟨H, forward, inverse, start, center, radii, pole, ?_, fixed⟩
  intro r
  let p : Radius := ⟨r, positive.trans_le r.property.1⟩
  have clipped : clip p = r := projIcc_val order r
  simpa only [Function.comp_apply, clipped] using finish p

/-- Radial profiles on a punctured ball need not have a limiting direction at
the center.  Agreement at the outer boundary still gives an ambient isotopy
fixing that boundary, its exterior, the center, and the return ray. -/
theorem radial_graph_isotopy_punctured_ball (q : UnitDir) {R : ℝ} (positive : 0 < R)
    (f g : Ioc (0 : ℝ) R → UnitDir) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ r, (f r : Space) ≠ q) (hg : ∀ r, (g r : Space) ≠ q)
    (boundary : ∀ r : Ioc (0 : ℝ) R, (r : ℝ) = R → f r = g r) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t, H t 0 = 0) ∧
      (∀ t x, ‖H t x‖ = ‖x‖) ∧
      (∀ t (r : Radius), H t ((r : ℝ) • (q : Space)) = (r : ℝ) • (q : Space)) ∧
      (∀ r : Ioc (0 : ℝ) R, H 1 ((r : ℝ) • (f r : Space)) =
        (r : ℝ) • (g r : Space)) ∧
      ∀ t x, R ≤ ‖x‖ → H t x = x := by
  let clip (r : Radius) : Ioc (0 : ℝ) R :=
    ⟨min (r : ℝ) R, lt_min r.property positive, min_le_right _ _⟩
  have cc : Continuous clip :=
    (continuous_subtype_val.min continuous_const).subtype_mk _
  have same (r : Radius) (outside : (r : ℝ) ≤ 0 ∨ R ≤ (r : ℝ)) :
      f (clip r) = g (clip r) := by
    rcases outside with low | high
    · exact (not_le_of_gt r.property low).elim
    · apply boundary
      exact min_eq_right high
  obtain ⟨H, forward, inverse, start, center, radii, pole, finish, fixed⟩ :=
    radial_graph_isotopy_supported q (f ∘ clip) (g ∘ clip) (cf.comp cc) (cg.comp cc)
      (fun r => hf (clip r)) (fun r => hg (clip r)) 0 R same
  refine ⟨H, forward, inverse, start, center, radii, pole, ?_, ?_⟩
  · intro r
    let p : Radius := ⟨r, r.property.1⟩
    have clipped : clip p = r := Subtype.ext (min_eq_left r.property.2)
    simpa only [Function.comp_apply, clipped] using finish p
  · intro t x outside
    exact fixed t x (.inr outside)

/-- The trace of a radial graph on a set of positive radii. -/
def radialTrace (f : Radius → UnitDir) (R : Set Radius) : Set Space :=
  (fun r : Radius => (r : ℝ) • (f r : Space)) '' R

/-- A fixed return ray includes its endpoint at the origin. -/
def returnRay (q : UnitDir) : Set Space :=
  (fun r : ℝ => r • (q : Space)) '' Ici 0

/-- The supported radial motion gives the project's actual relative ambient
isotopy relation.  Its fixed set contains the entire return ray, the two shell
boundaries, and all points outside the shell. -/
theorem radial_traces_ambient_isotopic_fixing (q : UnitDir) (f g : Radius → UnitDir)
    (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ r, (f r : Space) ≠ q) (hg : ∀ r, (g r : Space) ≠ q)
    (r₀ r₁ : ℝ)
    (same : ∀ r : Radius, (r : ℝ) ≤ r₀ ∨ r₁ ≤ (r : ℝ) → f r = g r)
    (R : Set Radius) :
    AmbientIsotopicFixing ({x : Space | ‖x‖ ≤ r₀ ∨ r₁ ≤ ‖x‖} ∪ returnRay q)
      (radialTrace f R) (radialTrace g R) := by
  obtain ⟨H, forward, inverse, start, center, _, pole, finish, fixed⟩ :=
    radial_graph_isotopy_supported q f g cf cg hf hg r₀ r₁ same
  refine ⟨H, forward, inverse, start, ?_, ?_⟩
  · intro t x hx
    rcases hx with outside | onRay
    · exact fixed t x outside
    · obtain ⟨r, hr, rfl⟩ := onRay
      change 0 ≤ r at hr
      rcases hr.eq_or_lt with zero | positive
      · subst r
        simpa using center t
      · exact pole t ⟨r, positive⟩
  · change H 1 '' ((fun r : Radius => (r : ℝ) • (f r : Space)) '' R) =
      (fun r : Radius => (r : ℝ) • (g r : Space)) '' R
    rw [image_image]
    exact image_congr (fun r _ => finish r)

end
end Trefoil.FixedReturn
