import Intrexagon.FixedReturn.AnchoredGeometry
import Trefoil.Planarity

/-!
# Collisions of a moving chord with a fixed return

The return endpoints `a` and `f` stay fixed.  The left endpoint `c` of the
active chord also stays fixed; only its right source parameter `d` varies.
Every proper collision lies in the anchored plane.  Plane transversality
then gives finite collision times on compact intervals and a nonzero
normal derivative at each collision.

These statements concern the actual chord and its signed height.  They do
not identify a whole polygonal family with a physical crossing resolution.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
open private independent_three from GoodPlaneExtraction
noncomputable section

/-- The interiors of the active chord CD and the fixed return AF meet. -/
def ChordReturnCollision (K : AnalyticKnot) (a c f d : ℝ) : Prop :=
  ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
    edge (K.curve c) (K.curve d) u = edge (K.curve a) (K.curve f) v

/-- Transversality at the anchor rules out an identically zero analytic
height, so no global nonplanarity premise is needed here. -/
theorem AnchoredGoodCut.finite_hits {K : AnalyticKnot} {a f : ℝ}
    (G : AnchoredGoodCut K a f) (lo hi : ℝ) :
    {d ∈ Icc lo hi | G.normal (K.curve d) = G.level}.Finite := by
  let h (d : ℝ) := G.normal (K.curve d)-G.level
  have analyticH : AnalyticOnNhd ℝ h univ := fun d _ =>
    ((G.normal.analyticAt _).comp (K.analytic d trivial)).sub analyticAt_const
  by_contra finite
  have many : {d ∈ Icc lo hi | G.normal (K.curve d) = G.level}.Infinite := finite
  obtain ⟨z, _, hz⟩ := many.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ h => h.1)
  have frequent : ∃ᶠ d in 𝓝[≠] z, h d = 0 :=
    (frequently_mem_iff_neBot.mpr hz).mono fun d hd => sub_eq_zero.mpr hd.2
  have ident := analyticH.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) frequent
  have eq : h = fun _ => 0 := funext fun d => ident (mem_univ d)
  have derivH : HasDerivAt h (G.normal (deriv K.curve a)) a :=
    (G.normal.hasFDerivAt.comp_hasDerivAt a
      (K.analytic a trivial).differentiableAt.hasDerivAt).sub_const G.level
  rw [eq] at derivH
  exact G.transverse a G.left_hit (derivH.unique (hasDerivAt_const a 0))

/-- Applying the plane normal to the collision equation forces D into the
same plane as A, C and F. -/
theorem ChordReturnCollision.mem_plane {K : AnalyticKnot} {a c f d : ℝ}
    {G : AnchoredGoodCut K a f} (hc : G.normal (K.curve c) = G.level)
    (hit : ChordReturnCollision K a c f d) :
    G.normal (K.curve d) = G.level := by
  obtain ⟨u, hu, v, _, eq⟩ := hit
  have heights := congrArg G.normal eq
  simp only [edge, map_add, map_smul, smul_eq_mul] at heights
  rw [hc, G.left_hit, G.right_hit] at heights
  have zero : u * (G.normal (K.curve d)-G.level) = 0 := by nlinarith [heights]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hu.1.ne')

/-- The active collision set is finite on every compact parameter interval. -/
theorem finite_chord_return_collisions {K : AnalyticKnot} {a c f : ℝ}
    (G : AnchoredGoodCut K a f) (hc : G.normal (K.curve c) = G.level)
    (lo hi : ℝ) : {d ∈ Icc lo hi | ChordReturnCollision K a c f d}.Finite :=
  (G.finite_hits lo hi).subset (fun _ h => ⟨h.1, h.2.mem_plane hc⟩)

/-- A collision can be placed in a window containing no other active
collision in the compact interval. -/
theorem isolated_chord_return_collision {K : AnalyticKnot} {a c f lo hi d₀ : ℝ}
    (G : AnchoredGoodCut K a f) (hc : G.normal (K.curve c) = G.level) :
    ∃ δ > 0, ∀ d ∈ Icc lo hi, |d-d₀| < δ →
      ChordReturnCollision K a c f d → d = d₀ := by
  let events := {d ∈ Icc lo hi | ChordReturnCollision K a c f d}
  have finite : events.Finite := finite_chord_return_collisions G hc lo hi
  have near : ∀ᶠ d in 𝓝 d₀, d ∉ events \ {d₀} :=
    (finite.sdiff (t := {d₀})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ, positive, all⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ, positive, ?_⟩
  intro d hd small hit
  by_contra ne
  exact all (by simpa [Metric.mem_ball, Real.dist_eq] using small) ⟨⟨hd, hit⟩, ne⟩

/-- A properly ordered collision supplies the two original closed arcs. -/
theorem ChordReturnCollision.originalArcCut {K : AnalyticKnot} {a c f d : ℝ}
    {G : AnchoredGoodCut K a f} (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (hit : ChordReturnCollision K a c f d) : OriginalArcCut K a c d f G :=
  ⟨order, ⟨hc, hit.mem_plane hc⟩, hit⟩

/-- At a proper collision the two chord directions are independent. -/
theorem ChordReturnCollision.independent_directions {K : AnalyticKnot} {a c f d : ℝ}
    {G : AnchoredGoodCut K a f} (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (hit : ChordReturnCollision K a c f d) :
    LinearIndependent ℝ ![K.curve d-K.curve c, K.curve f-K.curve a] := by
  obtain ⟨ac, cd, df, short⟩ := order
  have hd := hit.mem_plane hc
  obtain ⟨u, _, v, hv, cross⟩ := hit
  have base := G.noThree c d a (by tauto) hc hd G.left_hit
    (curve_distinct_short K cd (by linarith))
    (curve_distinct_short K ac (by linarith)).symm
    (curve_distinct_short K (ac.trans cd) (by linarith)).symm
  have rel : K.curve a-K.curve c =
      u • (K.curve d-K.curve c)-v • (K.curve f-K.curve a) := by
    calc
      _ = u • (K.curve d-K.curve c)-v • (K.curve f-K.curve a) +
          (edge (K.curve a) (K.curve f) v-edge (K.curve c) (K.curve d) u) := by
            unfold edge; module
      _ = _ := by rw [cross, sub_self, add_zero]
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  simp only [Fin.sum_univ_two] at eq
  change k 0 • (K.curve d-K.curve c)+k 1 • (K.curve f-K.curve a) = 0 at eq
  have dep : (v*k 0+u*k 1) • (K.curve d-K.curve c) +
      (-k 1) • (K.curve a-K.curve c) = 0 := by
    rw [rel]
    calc
      _ = v • (k 0 • (K.curve d-K.curve c)+k 1 • (K.curve f-K.curve a)) := by module
      _ = 0 := by rw [eq, smul_zero]
  have coeff := Fintype.linearIndependent_iff.mp base ![v*k 0+u*k 1,-k 1]
    (by simpa [Fin.sum_univ_two] using dep)
  have k1 : k 1 = 0 := by simpa using coeff 1
  have k0 : k 0 = 0 := by
    have h : v*k 0 = 0 := by simpa [k1] using coeff 0
    exact (mul_eq_zero.mp h).resolve_left hv.1.ne'
  fin_cases i
  · exact k0
  · exact k1

/-- The moving endpoint velocity is transverse to the two chord directions.
The velocity is at D, while the return AF remains fixed. -/
theorem ChordReturnCollision.transverse_moving_endpoint {K : AnalyticKnot} {a c f d : ℝ}
    {G : AnchoredGoodCut K a f} (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (hit : ChordReturnCollision K a c f d) :
    LinearIndependent ℝ ![deriv K.curve d, K.curve d-K.curve c, K.curve f-K.curve a] := by
  have hd := hit.mem_plane hc
  exact independent_three (G.transverse d hd)
    (by rw [map_sub, hd, hc, sub_self])
    (by rw [map_sub, G.right_hit, G.left_hit, sub_self])
    (hit.independent_directions hc order)

private theorem swap_last_two {x y z : Space}
    (ind : LinearIndependent ℝ ![x,y,z]) : LinearIndependent ℝ ![x,z,y] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have all := Fintype.linearIndependent_iff.mp ind ![k 0,k 2,k 1]
    (by simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using eq)
  fin_cases i
  · exact all 0
  · exact all 2
  · exact all 1

/-- Projection along the moving endpoint velocity gives a unique interior
crossing with the same fixed return AF near the collision.  Its signed
normal coordinate changes sign with the source displacement.

The existing source-resolution calculation is applied with the active chord
as its moving segment.  No return endpoint moves in this specialization. -/
theorem ChordReturnCollision.projected_crossings {K : AnalyticKnot} {a c f d : ℝ}
    {G : AnchoredGoodCut K a f} (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d ∧ d < f ∧ f < a+1)
    (hit : ChordReturnCollision K a c f d) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ μ ∈ Ioo (0 : ℝ) 1, ∃ z : ℝ,
      edge (K.curve c) (K.curve (d+h)) lam-edge (K.curve a) (K.curve f) μ =
        z • deriv K.curve d ∧ (h ≠ 0 → 0 < h*z) ∧
      ∀ lam' μ' z' : ℝ,
        edge (K.curve c) (K.curve (d+h)) lam'-edge (K.curve a) (K.curve f) μ' =
          z' • deriv K.curve d → lam' = lam ∧ μ' = μ ∧ z' = z := by
  have transverse := swap_last_two (hit.transverse_moving_endpoint hc order)
  obtain ⟨lam, hlam, μ, hμ, cross⟩ := hit
  exact source_crossing_resolutions K hμ hlam cross.symm transverse

/-- Signed plane height of a point at fraction lam(d) along the active chord. -/
def chordHeight {K : AnalyticKnot} {a f : ℝ} (G : AnchoredGoodCut K a f)
    (c : ℝ) (lam : ℝ → ℝ) (d : ℝ) : ℝ :=
  G.normal (edge (K.curve c) (K.curve d) (lam d))-G.level

theorem chordHeight_eq {K : AnalyticKnot} {a c f : ℝ}
    (G : AnchoredGoodCut K a f) (hc : G.normal (K.curve c) = G.level)
    (lam : ℝ → ℝ) (d : ℝ) :
    chordHeight G c lam d = lam d * (G.normal (K.curve d)-G.level) := by
  simp only [chordHeight, edge, map_add, map_smul, smul_eq_mul, hc]
  ring

/-- At a collision, the derivative of the fraction drops out because the
height itself vanishes.  The resulting coefficient is the actual lam(d). -/
theorem chordHeight_hasDerivAt {K : AnalyticKnot} {a c f d : ℝ}
    (G : AnchoredGoodCut K a f) (hc : G.normal (K.curve c) = G.level)
    (hit : ChordReturnCollision K a c f d)
    {lam : ℝ → ℝ} (dlam : DifferentiableAt ℝ lam d) :
    HasDerivAt (chordHeight G c lam) (lam d * G.normal (deriv K.curve d)) d := by
  have hd := hit.mem_plane hc
  have derivative := dlam.hasDerivAt.mul
    ((G.normal.hasFDerivAt.comp_hasDerivAt d
      (K.analytic d trivial).differentiableAt.hasDerivAt).sub_const G.level)
  have eq : chordHeight G c lam = fun s => lam s * (G.normal (K.curve s)-G.level) :=
    funext (chordHeight_eq G hc lam)
  rw [eq]
  simpa only [Function.comp_def, Pi.mul_apply, hd, sub_self, mul_zero, zero_add] using! derivative

theorem chordHeight_deriv_ne_zero {K : AnalyticKnot} {a c f d : ℝ}
    (G : AnchoredGoodCut K a f) (hc : G.normal (K.curve c) = G.level)
    (hit : ChordReturnCollision K a c f d)
    {lam : ℝ → ℝ} (dlam : DifferentiableAt ℝ lam d) (positive : 0 < lam d) :
    deriv (chordHeight G c lam) d ≠ 0 := by
  rw [(chordHeight_hasDerivAt G hc hit dlam).deriv]
  exact mul_ne_zero positive.ne' (G.transverse d (hit.mem_plane hc))

/-- A scalar function with a simple zero takes the signs prescribed by its
derivative on the two sides.  The statement retains the derivative's sign. -/
theorem simple_zero_crosses {β : ℝ → ℝ} {d₀ m : ℝ}
    (derivative : HasDerivAt β m d₀) (zero : β d₀ = 0) (nonzero : m ≠ 0) :
    ∃ δ > 0,
      (∀ d ∈ Ioo (d₀-δ) d₀, β d * m < 0) ∧
      (∀ d ∈ Ioo d₀ (d₀+δ), 0 < β d * m) := by
  have limit : Tendsto (fun d => slope β d₀ d * m) (𝓝[≠] d₀) (𝓝 (m*m)) :=
    derivative.tendsto_slope.mul_const m
  have positive : ∀ᶠ d in 𝓝[≠] d₀, 0 < slope β d₀ d * m :=
    limit.eventually (eventually_gt_nhds (mul_self_pos.mpr nonzero))
  have near : ∀ᶠ d in 𝓝 d₀, d ≠ d₀ → 0 < (β d * m) / (d-d₀) := by
    filter_upwards [eventually_nhdsWithin_iff.mp positive] with d h hd
    have pos := h hd
    simpa only [slope, vsub_eq_sub, smul_eq_mul, zero, sub_zero,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using pos
  obtain ⟨δ, hp, all⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ, hp, ?_, ?_⟩
  · intro d hd
    have small : d ∈ ball d₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hd.2)]
      linarith [hd.1]
    have positive := all small hd.2.ne
    exact (div_pos_iff.mp positive).resolve_left (fun h => (not_lt_of_ge (sub_neg.mpr hd.2).le) h.2) |>.1
  · intro d hd
    have small : d ∈ ball d₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hd.1)]
      linarith [hd.2]
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hd.1)).mp (all small hd.1.ne')

/-- The signed height of the active chord crosses zero simply at a proper
return collision, whenever its chosen fraction is differentiable and positive. -/
theorem chordHeight_crosses {K : AnalyticKnot} {a c f d₀ : ℝ}
    (G : AnchoredGoodCut K a f) (hc : G.normal (K.curve c) = G.level)
    (hit : ChordReturnCollision K a c f d₀)
    {lam : ℝ → ℝ} (dlam : DifferentiableAt ℝ lam d₀) (positive : 0 < lam d₀) :
    let m := lam d₀ * G.normal (deriv K.curve d₀)
    ∃ δ > 0,
      (∀ d ∈ Ioo (d₀-δ) d₀, chordHeight G c lam d * m < 0) ∧
      (∀ d ∈ Ioo d₀ (d₀+δ), 0 < chordHeight G c lam d * m) := by
  apply simple_zero_crosses (chordHeight_hasDerivAt G hc hit dlam)
  · rw [chordHeight_eq G hc, hit.mem_plane hc, sub_self, mul_zero]
  · exact mul_ne_zero positive.ne' (G.transverse d₀ (hit.mem_plane hc))

end
end Trefoil.FixedReturn
