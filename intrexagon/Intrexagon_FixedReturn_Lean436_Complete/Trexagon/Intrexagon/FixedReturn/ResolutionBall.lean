import Intrexagon.FixedReturn.PhysicalResolution

/-!
# Euclidean locality of a normal resolution

Any prescribed crossing ball contains the original and bumped central chord
points on the support of a sufficiently narrow height profile with sufficiently
small amplitude.  The estimate uses the literal affine chord, so no additional
regularity or isotopy assumption is needed.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric
open scoped Topology
noncomputable section

/-- Choose a height interval and a positive amplitude bound before choosing
its bump profile.  Every profile in `[0,1]` supported in that interval changes
only chord points that, both before and after the change, lie in the prescribed
Euclidean crossing ball. -/
theorem normal_bump_ball_window
    (g : ℝ → Space) (N : Space) {c d₀ lam₀ δ : ℝ}
    (cd : c < d₀) (interior : lam₀ ∈ Ioo (0 : ℝ) 1) (radius : 0 < δ) :
    ∃ L U ε : ℝ,
      c + lam₀ * (d₀ - c) ∈ Ioo L U ∧ Ioo L U ⊆ Ioo c d₀ ∧ 0 < ε ∧
      ∀ (χ : ℝ → ℝ) (amp : ℝ),
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Ioo L U →
        |amp| < ε → ∀ x : ℝ, χ x ≠ 0 →
          advancingChord g c d₀ x ∈ ball (edge (g c) (g d₀) lam₀) δ ∧
          advancingChord g c d₀ x + (amp * χ x) • N ∈
            ball (edge (g c) (g d₀) lam₀) δ := by
  let x₀ := c + lam₀ * (d₀ - c)
  let X := edge (g c) (g d₀) lam₀
  let q (x : ℝ) := edge (g c) (g d₀) ((x - c) / (d₀ - c))
  have inside : x₀ ∈ Ioo c d₀ := by
    dsimp [x₀]
    constructor <;> nlinarith [interior.1, interior.2, cd]
  have atCrossing : q x₀ = X := by
    have fraction : (x₀ - c) / (d₀ - c) = lam₀ := by
      dsimp [x₀]
      field_simp [sub_ne_zero.mpr cd.ne']
      ring
    simp only [q, fraction, X]
  have continuousQ : Continuous q := by unfold q edge; fun_prop
  have atCrossingIn : q x₀ ∈ ball X (δ / 2) := by
    rw [atCrossing]
    exact mem_ball_self (half_pos radius)
  have near : ∀ᶠ x in 𝓝 x₀, x ∈ Ioo c d₀ ∧ q x ∈ ball X (δ / 2) := by
    filter_upwards [Ioo_mem_nhds inside.1 inside.2,
      continuousQ.continuousAt.eventually (isOpen_ball.mem_nhds atCrossingIn)] with x hx hq
    exact ⟨hx,hq⟩
  obtain ⟨L, U, central, within⟩ := near.exists_Ioo_subset
  let ε := δ / (2 * (‖N‖ + 1))
  have epsPositive : 0 < ε := by dsimp [ε]; positivity
  refine ⟨L, U, ε, central, fun x hx => (within hx).1, epsPositive, ?_⟩
  intro χ amp bounds support small x active
  have hx : x ∈ Ioo L U := support active
  have data := within hx
  have chord : advancingChord g c d₀ x = q x :=
    advancingChord_on_prefix g data.1.1.le data.1.2.le
  have normPositive : 0 < ‖N‖ + 1 := by positivity
  have amplitude : |amp| * ‖N‖ < δ / 2 := by
    calc
      _ ≤ |amp| * (‖N‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg amp)
      _ < ε * (‖N‖ + 1) := mul_lt_mul_of_pos_right small normPositive
      _ = δ / 2 := by dsimp [ε]; field_simp
  have displacement : ‖(amp * χ x) • N‖ < δ / 2 := by
    calc
      _ = (|amp| * χ x) * ‖N‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bounds x).1]
      _ ≤ |amp| * ‖N‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg amp) (bounds x).2)
          (norm_nonneg N)
      _ < δ / 2 := amplitude
  have oldDistance : dist (q x) X < δ / 2 := data.2
  have newDistance : dist (q x + (amp * χ x) • N) X < δ := by
    calc
      _ ≤ dist (q x + (amp * χ x) • N) (q x) + dist (q x) X := dist_triangle _ _ _
      _ = ‖(amp * χ x) • N‖ + dist (q x) X := by rw [dist_eq_norm, add_sub_cancel_left]
      _ < δ / 2 + δ / 2 := add_lt_add displacement oldDistance
      _ = δ := by ring
  rw [chord]
  exact ⟨oldDistance.trans (by linarith), newDistance⟩

/-- If every potentially changed point lies inside the ball both before and
after a normal bump, then the two traces agree exactly outside that ball. -/
theorem normal_bump_trace_outside_ball
    (q : ℝ → Space) (χ : ℝ → ℝ) (N : Space) (amp : ℝ)
    (S : Set ℝ) (X : Space) (δ : ℝ)
    (inside : ∀ x ∈ S, χ x ≠ 0 →
      q x ∈ ball X δ ∧ q x + (amp * χ x) • N ∈ ball X δ) :
    ((fun x => q x + (amp * χ x) • N) '' S) \ ball X δ =
      (q '' S) \ ball X δ := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,outside⟩
    have zero : χ x = 0 := by
      by_contra active
      exact outside (inside x hx active).2
    simpa [zero] using And.intro (show q x ∈ q '' S from ⟨x,hx,rfl⟩)
      (show q x ∉ ball X δ by simpa [zero] using outside)
  · rintro ⟨⟨x,hx,rfl⟩,outside⟩
    have zero : χ x = 0 := by
      by_contra active
      exact outside (inside x hx active).1
    refine ⟨⟨x,hx,?_⟩,outside⟩
    simp [zero]

end
end Trefoil.FixedReturn
