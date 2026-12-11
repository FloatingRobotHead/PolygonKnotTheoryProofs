import Intrexagon.FixedReturn.PhysicalResolution
import Intrexagon.FixedReturn.OrderedMotion
import Intrexagon.FixedReturn.ResolutionBall

/-!
# Normal-resolution comparison in original source coordinates

The analytic projected fractions are indexed by the original source
parameter. The graph-motion theorem is indexed by linear height. This file
constructs the change of variables using the actual inverse height map and
proves the endpoint trace identities. No analytic inverse is assumed:
continuity of the inverse supplies all scalar regularity needed by the
explicit normal repair.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
open private independent_three from GoodPlaneExtraction
noncomputable section

/-- Adjoining retained points preserves the full fixed-set guarantee of an
ambient isotopy, including protected points not themselves in the trace. -/
theorem relative_isotopy_union_preserving {P R S T : Set Space}
    (motion : AmbientIsotopicFixing P S T) (fixed : R ⊆ P) :
    AmbientIsotopicFixing P (R ∪ S) (R ∪ T) := by
  obtain ⟨H, forward, inverse, start, fixes, finish⟩ := motion
  have imageR : H 1 '' R = R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [fixes 1 x (fixed hx)] using hx
    · intro hy; exact ⟨y, hy, fixes 1 y (fixed hy)⟩
  exact ⟨H, forward, inverse, start, fixes, by rw [image_union, imageR, finish]⟩

/-- Correct a transverse direction by a vector in the cutting plane so it
preserves any chosen height that increases along the central chord. The
result is transverse to the plane; perpendicularity is not asserted. -/
theorem horizontal_transverse_direction (normal p : Space →L[ℝ] ℝ)
    (nonzero : normal ≠ 0) {U : Space} (inPlane : normal U = 0)
    (height_nonzero : p U ≠ 0) : ∃ N : Space, normal N = 1 ∧ p N = 0 := by
  obtain ⟨V, normalV, _⟩ := exists_normal_direction normal nonzero
  refine ⟨V - (p V / p U) • U, ?_, ?_⟩
  · simp only [map_sub, map_smul, smul_eq_mul, inPlane, mul_zero, sub_zero, normalV]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ height_nonzero, sub_self]

/-- Analytic crossing coordinates in a direction compatible with the actual
private height. No compatibility between that height and the Euclidean
plane normal is assumed. -/
theorem ChordReturnCollision.height_projected_crossing
    {K : AnalyticKnot} {a c f d₀ : ℝ} {G : AnchoredGoodCut K a f}
    (hc : G.normal (K.curve c) = G.level)
    (order : a < c ∧ c < d₀ ∧ d₀ < f ∧ f < a + 1)
    (hit : ChordReturnCollision K a c f d₀)
    (p : Space →L[ℝ] ℝ) (increasing : p (K.curve d₀ - K.curve c) ≠ 0) :
    ∃ (N : Space) (lam mu z : ℝ → ℝ), G.normal N = 1 ∧ p N = 0 ∧
      AnalyticAt ℝ lam d₀ ∧ AnalyticAt ℝ mu d₀ ∧ AnalyticAt ℝ z d₀ ∧
      lam d₀ ∈ Ioo (0 : ℝ) 1 ∧ mu d₀ ∈ Ioo (0 : ℝ) 1 ∧ z d₀ = 0 ∧
      ∀ᶠ s in 𝓝 d₀,
        edge (K.curve c) (K.curve s) (lam s) -
          edge (K.curve a) (K.curve f) (mu s) = z s • N ∧
        (∀ u v w : ℝ,
          edge (K.curve c) (K.curve s) u - edge (K.curve a) (K.curve f) v = w • N →
            u = lam s ∧ v = mu s ∧ w = z s) := by
  have hd := hit.mem_plane hc
  have hU : G.normal (K.curve d₀ - K.curve c) = 0 := by simp only [map_sub, hd, hc, sub_self]
  have hW : G.normal (K.curve f - K.curve a) = 0 := by
    simp only [map_sub, G.right_hit, G.left_hit, sub_self]
  obtain ⟨N, normalN, horizontal⟩ := horizontal_transverse_direction
    G.normal p G.normal_ne_zero hU increasing
  have trans : LinearIndependent ℝ ![N, K.curve d₀ - K.curve c, K.curve f - K.curve a] :=
    independent_three (normalN.trans_ne one_ne_zero) hU hW (hit.independent_directions hc order)
  obtain ⟨u₀, hu, v₀, hv, cross⟩ := hit
  obtain ⟨lam, mu, z, al, am, az, lv, mv, zv, near⟩ :=
    analytic_projected_crossing_direction K.curve (K.analytic d₀ trivial) trans hu hv cross
  refine ⟨N, lam, mu, z, normalN, horizontal, al, am, az, lv ▸ hu, mv ▸ hv, zv, ?_⟩
  exact near.mono fun _ hs => hs.2.2

namespace HeightCoordinates

/-- The height-coordinate advancing image is the actual original chord and
the original uncut suffix, independently of the chosen height coordinate. -/
theorem heightChord_image
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) :
    advancingChord H.graph (p (K.curve c)) (p (K.curve d)) ''
      Icc (p (K.curve c)) (p (K.curve e)) =
      chordTrace K.curve c d ∪ K.curve '' Icc d e := by
  rw [←H.height_image hc he (hd.1.trans hd.2), image_image]
  exact H.advance_image hc he hd

/-- A central chord trace with a normal bump, parameterized on the original
source window. The scalar profile is evaluated at the actual linear height. -/
def bumpedSourceTrace
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r : ℝ}
    (H : HeightCoordinates K p l r) (c d₀ e amplitude : ℝ)
    (χ : ℝ → ℝ) (N : Space) : Set Space :=
  (fun t => H.advance c d₀ t + (amplitude * χ (p (K.curve t))) • N) '' Icc c e

theorem bumpedSourceTrace_height_image
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d₀ e amplitude : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (ce : c ≤ e) (χ : ℝ → ℝ) (N : Space) :
    (fun x => advancingChord H.graph (p (K.curve c)) (p (K.curve d₀)) x +
      (amplitude * χ x) • N) '' Icc (p (K.curve c)) (p (K.curve e)) =
      H.bumpedSourceTrace c d₀ e amplitude χ N := by
  rw [←H.height_image hc he ce, image_image]
  rfl

/-- Transfer the explicit repaired graph motion to the actual original
source family. Projected uniqueness is an analytic source-coordinate fact;
all height-coordinate versions are derived through the inverse map. -/
theorem source_resolution_localized_nearby_ambient
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d₀ e f supportL supportU : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (inside : d₀ ∈ Ioo c e) (nonzero : p (deriv K.curve c) ≠ 0)
    {N : Space} (horizontal : p N = 0) {lam z : ℝ → ℝ}
    (continuousLam : ContinuousAt lam d₀) (analyticZ : AnalyticAt ℝ z d₀)
    (interior : lam d₀ ∈ Ioo (0 : ℝ) 1) (central : z d₀ = 0)
    (unique : ∀ᶠ s in 𝓝 d₀, ∀ u v w : ℝ,
      edge (K.curve c) (K.curve s) u - edge (K.curve a) (K.curve f) v = w • N →
        u = lam s ∧ w = z s)
    (originalClear : Disjoint (K.curve '' Icc c e) (chordTrace K.curve a f))
    (supportWindow : p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c)) ∈
      Ioo supportL supportU)
    (R : Set Space) (closedR : IsClosed R)
    (centralClear : Disjoint
      (chordTrace K.curve c d₀ ∪ K.curve '' Icc d₀ e) R) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ χ (p (K.curve c)) = 0 ∧ χ (p (K.curve e)) = 0 ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ Function.support χ ⊆ Ioo supportL supportU ∧
      χ (p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c))) = 1 ∧
      ∀ᶠ dstar in 𝓝 d₀, z dstar ≠ 0 →
        AmbientIsotopicFixing
          ((R ∪ chordTrace K.curve a f) ∪
            {y : Space | p y ≤ p (K.curve c) ∨ p (K.curve e) ≤ p y})
          (chordTrace K.curve c dstar ∪ K.curve '' Icc dstar e)
          (H.bumpedSourceTrace c d₀ e (z dstar) χ N) := by
  have cmem := Ioo_subset_Icc_self hc
  have dmem : d₀ ∈ Icc l r := (Icc_subset_Icc cmem.1 he.2) (Ioo_subset_Icc_self inside)
  have ce := inside.1.le.trans inside.2.le
  have insideHeight : p (K.curve d₀) ∈ Ioo (p (K.curve c)) (p (K.curve e)) :=
    ⟨H.increasing cmem dmem inside.1, H.increasing dmem he inside.2⟩
  let zl : ℝ → ℝ := z ∘ H.inverse
  let ll : ℝ → ℝ := lam ∘ H.inverse
  have inverseAt : H.inverse (p (K.curve d₀)) = d₀ := H.source_inverse d₀ dmem
  have inverseLimit : Tendsto H.inverse (𝓝 (p (K.curve d₀))) (𝓝 d₀) := by
    simpa only [inverseAt] using H.continuous_inverse.tendsto (p (K.curve d₀))
  have ll_cont : ContinuousAt ll (p (K.curve d₀)) :=
    continuousLam.comp_of_eq H.continuous_inverse.continuousAt inverseAt
  have zl_cont : ∀ᶠ x in 𝓝 (p (K.curve d₀)), ContinuousAt zl x := by
    filter_upwards [inverseLimit.eventually analyticZ.eventually_continuousAt] with x hx
    exact hx.comp H.continuous_inverse.continuousAt
  have height (x : ℝ) (hx : x ∈ Icc (p (K.curve c)) (p (K.curve e))) :
      p (H.graph x) = x := H.graph_height
    ⟨(H.increasing.monotoneOn (left_mem_Icc.mpr H.order.le) cmem cmem.1).trans hx.1,
      hx.2.trans (H.increasing.monotoneOn he (right_mem_Icc.mpr H.order.le) he.2)⟩
  have heightUnique : ∀ᶠ x in 𝓝 (p (K.curve d₀)), ∀ u v w : ℝ,
      edge (H.graph (p (K.curve c))) (H.graph x) u -
        edge (K.curve a) (K.curve f) v = w • N → u = ll x ∧ w = zl x := by
    filter_upwards [inverseLimit.eventually unique] with x hx
    intro u v w equation
    apply hx u v w
    simpa only [graph, Function.comp_apply, H.source_inverse c cmem] using equation
  have clearOriginalHeight (x : ℝ) (hx : x ∈ Icc (p (K.curve c)) (p (K.curve e))) :
      H.graph x ∉ edge (K.curve a) (K.curve f) '' Icc (0 : ℝ) 1 := by
    apply disjoint_left.mp originalClear
    have member : H.graph x ∈ H.graph '' Icc (p (K.curve c)) (p (K.curve e)) := ⟨x, hx, rfl⟩
    rw [H.graph_image cmem he ce] at member
    exact member
  have clearCentralHeight (x : ℝ) (hx : x ∈ Icc (p (K.curve c)) (p (K.curve e))) :
      advancingChord H.graph (p (K.curve c)) (p (K.curve d₀)) x ∉ R := by
    apply disjoint_left.mp centralClear
    rw [←H.heightChord_image cmem he (Ioo_subset_Icc_self inside)]
    exact ⟨x, hx, rfl⟩
  obtain ⟨χ, cχ, leftZero, rightZero, bounds, support, plateau, near⟩ :=
    normalRepair_localized_nearby_ambient H.graph p insideHeight H.continuous_graph.continuousOn
      (H.graph_hasDerivAt hc nonzero).differentiableAt height horizontal ll_cont zl_cont
      (by simpa only [ll, Function.comp_apply, inverseAt] using interior)
      (by simpa only [zl, Function.comp_apply, inverseAt] using central)
      heightUnique clearOriginalHeight
      (by simpa only [ll, Function.comp_apply, inverseAt] using supportWindow)
      R closedR clearCentralHeight
  have forwardHeight : Tendsto (fun s => p (K.curve s)) (𝓝 d₀) (𝓝 (p (K.curve d₀))) :=
    (p.continuous.comp K.analytic.continuous).tendsto d₀
  refine ⟨χ, cχ, leftZero, rightZero, bounds, support,
    by simpa only [ll, Function.comp_apply, inverseAt] using plateau, ?_⟩
  filter_upwards [forwardHeight.eventually near, Ioo_mem_nhds inside.1 inside.2] with dstar motion hd
  intro nonzeroZ
  have starMem : dstar ∈ Icc l r := (Icc_subset_Icc cmem.1 he.2) (Ioo_subset_Icc_self hd)
  have atStar : zl (p (K.curve dstar)) = z dstar := by
    simp only [zl, Function.comp_apply, H.source_inverse dstar starMem]
  have result := motion (by simpa only [atStar] using nonzeroZ)
  rw [H.heightChord_image cmem he (Ioo_subset_Icc_self hd),
    H.bumpedSourceTrace_height_image cmem he ce χ N, atStar] at result
  exact result

/-- Unrestricted-support form of the original-source comparison. The
stronger localized theorem can place the support in any chosen height
interval containing the central crossing. -/
theorem source_resolution_nearby_ambient
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d₀ e f : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (inside : d₀ ∈ Ioo c e) (nonzero : p (deriv K.curve c) ≠ 0)
    {N : Space} (horizontal : p N = 0) {lam z : ℝ → ℝ}
    (continuousLam : ContinuousAt lam d₀) (analyticZ : AnalyticAt ℝ z d₀)
    (interior : lam d₀ ∈ Ioo (0 : ℝ) 1) (central : z d₀ = 0)
    (unique : ∀ᶠ s in 𝓝 d₀, ∀ u v w : ℝ,
      edge (K.curve c) (K.curve s) u - edge (K.curve a) (K.curve f) v = w • N →
        u = lam s ∧ w = z s)
    (originalClear : Disjoint (K.curve '' Icc c e) (chordTrace K.curve a f))
    (R : Set Space) (closedR : IsClosed R)
    (centralClear : Disjoint
      (chordTrace K.curve c d₀ ∪ K.curve '' Icc d₀ e) R) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ χ (p (K.curve c)) = 0 ∧ χ (p (K.curve e)) = 0 ∧
      ∀ᶠ dstar in 𝓝 d₀, z dstar ≠ 0 →
        AmbientIsotopicFixing
          ((R ∪ chordTrace K.curve a f) ∪
            {y : Space | p y ≤ p (K.curve c) ∨ p (K.curve e) ≤ p y})
          (chordTrace K.curve c dstar ∪ K.curve '' Icc dstar e)
          (H.bumpedSourceTrace c d₀ e (z dstar) χ N) := by
  let x₀ := p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c))
  obtain ⟨χ, cχ, leftZero, rightZero, _, _, _, near⟩ :=
    H.source_resolution_localized_nearby_ambient hc he inside nonzero horizontal
      continuousLam analyticZ interior central unique originalClear
      (show x₀ ∈ Ioo (x₀-1) (x₀+1) by constructor <;> linarith)
      R closedR centralClear
  exact ⟨χ, cχ, leftZero, rightZero, near⟩

/-- The complete fixed retained trace can be included in the same actual
ambient motion when it lies in the explicitly fixed geometric region. -/
theorem source_resolution_with_retained
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d₀ e f : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (inside : d₀ ∈ Ioo c e) (nonzero : p (deriv K.curve c) ≠ 0)
    {N : Space} (horizontal : p N = 0) {lam z : ℝ → ℝ}
    (continuousLam : ContinuousAt lam d₀) (analyticZ : AnalyticAt ℝ z d₀)
    (interior : lam d₀ ∈ Ioo (0 : ℝ) 1) (central : z d₀ = 0)
    (unique : ∀ᶠ s in 𝓝 d₀, ∀ u v w : ℝ,
      edge (K.curve c) (K.curve s) u - edge (K.curve a) (K.curve f) v = w • N →
        u = lam s ∧ w = z s)
    (originalClear : Disjoint (K.curve '' Icc c e) (chordTrace K.curve a f))
    (R : Set Space) (closedR : IsClosed R)
    (centralClear : Disjoint
      (chordTrace K.curve c d₀ ∪ K.curve '' Icc d₀ e) R)
    (S : Set Space)
    (fixed : S ⊆ (R ∪ chordTrace K.curve a f) ∪
      {y : Space | p y ≤ p (K.curve c) ∨ p (K.curve e) ≤ p y}) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ χ (p (K.curve c)) = 0 ∧ χ (p (K.curve e)) = 0 ∧
      ∀ᶠ dstar in 𝓝 d₀, z dstar ≠ 0 →
        AmbientIsotopicFixing S
          (S ∪ (chordTrace K.curve c dstar ∪ K.curve '' Icc dstar e))
          (S ∪ H.bumpedSourceTrace c d₀ e (z dstar) χ N) := by
  obtain ⟨χ, cχ, leftZero, rightZero, near⟩ := H.source_resolution_nearby_ambient hc he inside
    nonzero horizontal continuousLam analyticZ interior central unique originalClear R closedR centralClear
  refine ⟨χ, cχ, leftZero, rightZero, ?_⟩
  filter_upwards [near] with dstar motion
  exact fun nonzeroZ => relative_isotopy_union_fixed (motion nonzeroZ) fixed

/-- An actual original-source collision admits height-preserving transverse
resolutions supported in any prescribed Euclidean crossing ball. The
direction, analytic fractions, separation and profile are all constructed.
The comparison fixes the retained set and the complete return; every
sufficiently nearby noncentral source state is covered.

The remote closed set must miss the central active trace, and the retained
set must lie in the displayed fixed region. These are geometric clearance
conditions, not assumptions of ambient motion. -/
theorem actual_crossing_ball_resolutions
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d₀ e f δ : ℝ}
    {G : AnchoredGoodCut K a f} (cut : OriginalArcCut K a c d₀ f G)
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (inside : d₀ ∈ Ioo c e) (ef : e < f) (nonzero : p (deriv K.curve c) ≠ 0)
    (radius : 0 < δ) (R : Set Space) (closedR : IsClosed R)
    (centralClear : Disjoint (chordTrace K.curve c d₀ ∪ K.curve '' Icc d₀ e) R)
    (S : Set Space)
    (fixed : S ⊆ (R ∪ chordTrace K.curve a f) ∪
      {y : Space | p y ≤ p (K.curve c) ∨ p (K.curve e) ≤ p y}) :
    ∃ (N : Space) (lam mu z χ : ℝ → ℝ),
      G.normal N = 1 ∧ p N = 0 ∧
      lam d₀ ∈ Ioo (0 : ℝ) 1 ∧ mu d₀ ∈ Ioo (0 : ℝ) 1 ∧
      edge (K.curve c) (K.curve d₀) (lam d₀) = edge (K.curve a) (K.curve f) (mu d₀) ∧
      AnalyticAt ℝ z d₀ ∧ z d₀ = 0 ∧
      HasDerivAt z (lam d₀ * G.normal (deriv K.curve d₀)) d₀ ∧
      Continuous χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      Function.support χ ⊆ Ioo (p (K.curve c)) (p (K.curve d₀)) ∧
      χ (p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c))) = 1 ∧
      χ (p (K.curve c)) = 0 ∧ χ (p (K.curve e)) = 0 ∧
      (∀ amp : ℝ, edge (K.curve c) (K.curve d₀) (lam d₀) + amp • N ∈
        H.bumpedSourceTrace c d₀ e amp χ N) ∧
      ∀ᶠ dstar in 𝓝 d₀, dstar ≠ d₀ → z dstar ≠ 0 ∧
        AmbientIsotopicFixing (S ∪ chordTrace K.curve a f)
          (S ∪ (chordTrace K.curve c dstar ∪ K.curve '' Icc dstar e))
          (S ∪ H.bumpedSourceTrace c d₀ e (z dstar) χ N) ∧
        (S ∪ H.bumpedSourceTrace c d₀ e (z dstar) χ N) \
            ball (edge (K.curve c) (K.curve d₀) (lam d₀)) δ =
          (S ∪ (chordTrace K.curve c d₀ ∪ K.curve '' Icc d₀ e)) \
            ball (edge (K.curve c) (K.curve d₀) (lam d₀)) δ := by
  have cmem := Ioo_subset_Icc_self hc
  have dmem : d₀ ∈ Icc l r := (Icc_subset_Icc cmem.1 he.2) (Ioo_subset_Icc_self inside)
  have ce := inside.1.le.trans inside.2.le
  have heightOrder : p (K.curve c) < p (K.curve d₀) := H.increasing cmem dmem inside.1
  have heightNonzero : p (K.curve d₀ - K.curve c) ≠ 0 := by
    rw [map_sub]
    exact (sub_pos.mpr heightOrder).ne'
  have hit : ChordReturnCollision K a c f d₀ := cut.crosses
  obtain ⟨N, lam, mu, z, normalN, horizontal, al, _, az, hlam, hmu, central, projection⟩ :=
    hit.height_projected_crossing cut.hits.1 cut.order p heightNonzero
  have projected : ∀ᶠ s in 𝓝 d₀,
      edge (K.curve c) (K.curve s) (lam s) -
        edge (K.curve a) (K.curve f) (mu s) = z s • N := projection.mono fun _ h => h.1
  have unique : ∀ᶠ s in 𝓝 d₀, ∀ u v w : ℝ,
      edge (K.curve c) (K.curve s) u - edge (K.curve a) (K.curve f) v = w • N →
        u = lam s ∧ w = z s := by
    filter_upwards [projection] with s hs
    intro u v w eq
    exact ⟨(hs.2 u v w eq).1, (hs.2 u v w eq).2.2⟩
  have derivative := normal_separation_hasDerivAt G cut.hits.1 hit normalN al.differentiableAt projected
  have punctured := normal_separation_eventually_ne G cut.hits.1 hit normalN
    al.differentiableAt hlam.1 projected
  have regular := G.no_original_return_contact (cut.order.1.trans (cut.order.2.1.trans cut.order.2.2.1))
    cut.order.2.2.2
  have originalClear := original_interval_misses_regular_return K cut.order.1 ef cut.order.2.2.2 regular
  obtain ⟨L, U, ε, supportWindow, supportInside, epsPositive, ballControl⟩ :=
    normal_bump_ball_window H.graph N heightOrder hlam radius
  obtain ⟨χ, cχ, leftZero, rightZero, bounds, support, plateau, near⟩ :=
    H.source_resolution_localized_nearby_ambient hc he inside nonzero horizontal al.continuousAt az
      hlam central unique originalClear supportWindow R closedR centralClear
  have crossing : edge (K.curve c) (K.curve d₀) (lam d₀) =
      edge (K.curve a) (K.curve f) (mu d₀) := by
    have eq := projected.self_of_nhds
    rw [central, zero_smul] at eq
    exact sub_eq_zero.mp eq
  let x₀ := p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c))
  have xbounds : x₀ ∈ Icc (p (K.curve c)) (p (K.curve d₀)) :=
    Ioo_subset_Icc_self (supportInside supportWindow)
  have xwindow : x₀ ∈ Icc (p (K.curve c)) (p (K.curve e)) :=
    ⟨xbounds.1, xbounds.2.trans (H.increasing.monotoneOn dmem he inside.2.le)⟩
  have fraction : (x₀ - p (K.curve c)) / (p (K.curve d₀) - p (K.curve c)) = lam d₀ := by
    dsimp only [x₀]
    field_simp [(sub_pos.mpr heightOrder).ne']
    ring
  have atCrossing : advancingChord H.graph (p (K.curve c)) (p (K.curve d₀)) x₀ =
      edge (K.curve c) (K.curve d₀) (lam d₀) := by
    rw [advancingChord_on_prefix H.graph xbounds.1 xbounds.2, fraction,
      H.graph_at cmem, H.graph_at dmem]
  have atBump (amp : ℝ) : edge (K.curve c) (K.curve d₀) (lam d₀) + amp • N ∈
      H.bumpedSourceTrace c d₀ e amp χ N := by
    rw [←H.bumpedSourceTrace_height_image cmem he ce χ N]
    exact ⟨x₀, xwindow, by dsimp only; rw [atCrossing, show χ x₀ = 1 from plateau, mul_one]⟩
  have small : ∀ᶠ s in 𝓝 d₀, |z s| < ε :=
    az.continuousAt.abs.eventually_lt_const (by simpa only [central, abs_zero] using epsPositive)
  refine ⟨N, lam, mu, z, χ, normalN, horizontal, hlam, hmu, crossing, az, central,
    derivative, cχ, bounds, support.trans supportInside, plateau, leftZero, rightZero, atBump, ?_⟩
  filter_upwards [near, punctured, small] with dstar motion nz smallAmp
  intro different
  have amplitudeNonzero := nz different
  have fullMotion := relative_isotopy_union_preserving (motion amplitudeNonzero) fixed
  have retainedMotion : AmbientIsotopicFixing (S ∪ chordTrace K.curve a f)
      (S ∪ (chordTrace K.curve c dstar ∪ K.curve '' Icc dstar e))
      (S ∪ H.bumpedSourceTrace c d₀ e (z dstar) χ N) := by
    obtain ⟨J, forward, inverse, start, fixes, finish⟩ := fullMotion
    refine ⟨J, forward, inverse, start, ?_, finish⟩
    intro t x hx
    rcases hx with retained | onReturn
    · exact fixes t x (fixed retained)
    · exact fixes t x (Or.inl (Or.inr onReturn))
  refine ⟨amplitudeNonzero, retainedMotion, ?_⟩
  have outside := normal_bump_trace_outside_ball
    (advancingChord H.graph (p (K.curve c)) (p (K.curve d₀))) χ N (z dstar)
    (Icc (p (K.curve c)) (p (K.curve e)))
    (edge (H.graph (p (K.curve c))) (H.graph (p (K.curve d₀))) (lam d₀)) δ
    (fun x _ active => ballControl χ (z dstar) bounds support smallAmp x active)
  rw [H.bumpedSourceTrace_height_image cmem he ce χ N,
    H.heightChord_image cmem he (Ioo_subset_Icc_self inside), H.graph_at cmem, H.graph_at dmem] at outside
  rw [union_sdiff_distrib, union_sdiff_distrib, outside]

/-- A common transverse direction and analytic crossing frame can be chosen
before the Euclidean localization radius, the height support interval, and
the amplitude bound.  Subsequent localizations retain exactly that frame. -/
theorem actual_crossing_uniform_resolutions
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d₀ e f : ℝ}
    {G : AnchoredGoodCut K a f} (cut : OriginalArcCut K a c d₀ f G)
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (inside : d₀ ∈ Ioo c e) (ef : e < f) (nonzero : p (deriv K.curve c) ≠ 0)
    (R : Set Space) (closedR : IsClosed R)
    (centralClear : Disjoint (chordTrace K.curve c d₀ ∪ K.curve '' Icc d₀ e) R)
    (S : Set Space)
    (fixed : S ⊆ (R ∪ chordTrace K.curve a f) ∪
      {y : Space | p y ≤ p (K.curve c) ∨ p (K.curve e) ≤ p y}) :
    ∃ (N : Space) (lam mu z : ℝ → ℝ),
      G.normal N = 1 ∧ p N = 0 ∧
      lam d₀ ∈ Ioo (0 : ℝ) 1 ∧ mu d₀ ∈ Ioo (0 : ℝ) 1 ∧
      edge (K.curve c) (K.curve d₀) (lam d₀) = edge (K.curve a) (K.curve f) (mu d₀) ∧
      AnalyticAt ℝ z d₀ ∧ z d₀ = 0 ∧
      HasDerivAt z (lam d₀ * G.normal (deriv K.curve d₀)) d₀ ∧
      lam d₀ * G.normal (deriv K.curve d₀) ≠ 0 ∧
      ∀ δ supportL supportU amplitudeBound : ℝ, 0 < δ →
        p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c)) ∈
          Ioo supportL supportU → 0 < amplitudeBound →
        ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
          Function.support χ ⊆ Ioo (p (K.curve c)) (p (K.curve d₀)) ∧
          Function.support χ ⊆ Ioo supportL supportU ∧
          χ (p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c))) = 1 ∧
          χ (p (K.curve c)) = 0 ∧ χ (p (K.curve e)) = 0 ∧
          (∀ amp : ℝ, edge (K.curve c) (K.curve d₀) (lam d₀) + amp • N ∈
            H.bumpedSourceTrace c d₀ e amp χ N) ∧
          ∀ᶠ dstar in 𝓝 d₀, dstar ≠ d₀ → z dstar ≠ 0 ∧ |z dstar| < amplitudeBound ∧
            AmbientIsotopicFixing (S ∪ chordTrace K.curve a f)
              (S ∪ (chordTrace K.curve c dstar ∪ K.curve '' Icc dstar e))
              (S ∪ H.bumpedSourceTrace c d₀ e (z dstar) χ N) ∧
            (S ∪ H.bumpedSourceTrace c d₀ e (z dstar) χ N) \
                ball (edge (K.curve c) (K.curve d₀) (lam d₀)) δ =
              (S ∪ (chordTrace K.curve c d₀ ∪ K.curve '' Icc d₀ e)) \
                ball (edge (K.curve c) (K.curve d₀) (lam d₀)) δ := by
  have cmem := Ioo_subset_Icc_self hc
  have dmem : d₀ ∈ Icc l r := (Icc_subset_Icc cmem.1 he.2) (Ioo_subset_Icc_self inside)
  have ce := inside.1.le.trans inside.2.le
  have heightOrder : p (K.curve c) < p (K.curve d₀) := H.increasing cmem dmem inside.1
  have heightNonzero : p (K.curve d₀ - K.curve c) ≠ 0 := by
    rw [map_sub]
    exact (sub_pos.mpr heightOrder).ne'
  have hit : ChordReturnCollision K a c f d₀ := cut.crosses
  obtain ⟨N, lam, mu, z, normalN, horizontal, al, _, az, hlam, hmu, central, projection⟩ :=
    hit.height_projected_crossing cut.hits.1 cut.order p heightNonzero
  have projected : ∀ᶠ s in 𝓝 d₀,
      edge (K.curve c) (K.curve s) (lam s) -
        edge (K.curve a) (K.curve f) (mu s) = z s • N := projection.mono fun _ h => h.1
  have unique : ∀ᶠ s in 𝓝 d₀, ∀ u v w : ℝ,
      edge (K.curve c) (K.curve s) u - edge (K.curve a) (K.curve f) v = w • N →
        u = lam s ∧ w = z s := by
    filter_upwards [projection] with s hs
    intro u v w eq
    exact ⟨(hs.2 u v w eq).1, (hs.2 u v w eq).2.2⟩
  have derivative := normal_separation_hasDerivAt G cut.hits.1 hit normalN al.differentiableAt projected
  have derivativeNonzero : lam d₀ * G.normal (deriv K.curve d₀) ≠ 0 :=
    mul_ne_zero hlam.1.ne' (G.transverse d₀ cut.hits.2)
  have punctured := normal_separation_eventually_ne G cut.hits.1 hit normalN
    al.differentiableAt hlam.1 projected
  have regular := G.no_original_return_contact (cut.order.1.trans (cut.order.2.1.trans cut.order.2.2.1))
    cut.order.2.2.2
  have originalClear := original_interval_misses_regular_return K cut.order.1 ef cut.order.2.2.2 regular
  have crossing : edge (K.curve c) (K.curve d₀) (lam d₀) =
      edge (K.curve a) (K.curve f) (mu d₀) := by
    have eq := projected.self_of_nhds
    rw [central, zero_smul] at eq
    exact sub_eq_zero.mp eq
  refine ⟨N, lam, mu, z, normalN, horizontal, hlam, hmu, crossing, az, central,
    derivative, derivativeNonzero, ?_⟩
  intro δ supportL supportU amplitudeBound radius requestedWindow amplitudePositive
  obtain ⟨L, U, ε, supportWindow, supportInside, epsPositive, ballControl⟩ :=
    normal_bump_ball_window H.graph N heightOrder hlam radius
  have combinedWindow :
      p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c)) ∈
        Ioo (max L supportL) (min U supportU) :=
    ⟨max_lt supportWindow.1 requestedWindow.1, lt_min supportWindow.2 requestedWindow.2⟩
  have combinedBall : Ioo (max L supportL) (min U supportU) ⊆ Ioo L U :=
    fun _ hx => ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have combinedRequested : Ioo (max L supportL) (min U supportU) ⊆ Ioo supportL supportU :=
    fun _ hx => ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩
  obtain ⟨χ, cχ, leftZero, rightZero, bounds, support, plateau, near⟩ :=
    H.source_resolution_localized_nearby_ambient hc he inside nonzero horizontal al.continuousAt az
      hlam central unique originalClear combinedWindow R closedR centralClear
  let x₀ := p (K.curve c) + lam d₀ * (p (K.curve d₀) - p (K.curve c))
  have xbounds : x₀ ∈ Icc (p (K.curve c)) (p (K.curve d₀)) :=
    Ioo_subset_Icc_self (supportInside supportWindow)
  have xwindow : x₀ ∈ Icc (p (K.curve c)) (p (K.curve e)) :=
    ⟨xbounds.1, xbounds.2.trans (H.increasing.monotoneOn dmem he inside.2.le)⟩
  have fraction : (x₀ - p (K.curve c)) / (p (K.curve d₀) - p (K.curve c)) = lam d₀ := by
    dsimp only [x₀]
    field_simp [(sub_pos.mpr heightOrder).ne']
    ring
  have atCrossing : advancingChord H.graph (p (K.curve c)) (p (K.curve d₀)) x₀ =
      edge (K.curve c) (K.curve d₀) (lam d₀) := by
    rw [advancingChord_on_prefix H.graph xbounds.1 xbounds.2, fraction,
      H.graph_at cmem, H.graph_at dmem]
  have atBump (amp : ℝ) : edge (K.curve c) (K.curve d₀) (lam d₀) + amp • N ∈
      H.bumpedSourceTrace c d₀ e amp χ N := by
    rw [←H.bumpedSourceTrace_height_image cmem he ce χ N]
    exact ⟨x₀, xwindow, by dsimp only; rw [atCrossing, show χ x₀ = 1 from plateau, mul_one]⟩
  have small : ∀ᶠ s in 𝓝 d₀, |z s| < ε :=
    az.continuousAt.abs.eventually_lt_const (by simpa only [central, abs_zero] using epsPositive)
  have requestedSmall : ∀ᶠ s in 𝓝 d₀, |z s| < amplitudeBound :=
    az.continuousAt.abs.eventually_lt_const (by simpa only [central, abs_zero] using amplitudePositive)
  refine ⟨χ, cχ, bounds, support.trans (combinedBall.trans supportInside),
    support.trans combinedRequested, plateau, leftZero, rightZero, atBump, ?_⟩
  filter_upwards [near, punctured, small, requestedSmall] with dstar motion nz smallAmp requestedAmp
  intro different
  have amplitudeNonzero := nz different
  have fullMotion := relative_isotopy_union_preserving (motion amplitudeNonzero) fixed
  have retainedMotion : AmbientIsotopicFixing (S ∪ chordTrace K.curve a f)
      (S ∪ (chordTrace K.curve c dstar ∪ K.curve '' Icc dstar e))
      (S ∪ H.bumpedSourceTrace c d₀ e (z dstar) χ N) := by
    obtain ⟨J, forward, inverse, start, fixes, finish⟩ := fullMotion
    refine ⟨J, forward, inverse, start, ?_, finish⟩
    intro t x hx
    rcases hx with retained | onReturn
    · exact fixes t x (fixed retained)
    · exact fixes t x (Or.inl (Or.inr onReturn))
  refine ⟨amplitudeNonzero, requestedAmp, retainedMotion, ?_⟩
  have outside := normal_bump_trace_outside_ball
    (advancingChord H.graph (p (K.curve c)) (p (K.curve d₀))) χ N (z dstar)
    (Icc (p (K.curve c)) (p (K.curve e)))
    (edge (H.graph (p (K.curve c))) (H.graph (p (K.curve d₀))) (lam d₀)) δ
    (fun x _ active => ballControl χ (z dstar) bounds (support.trans combinedBall) smallAmp x active)
  rw [H.bumpedSourceTrace_height_image cmem he ce χ N,
    H.heightChord_image cmem he (Ioo_subset_Icc_self inside), H.graph_at cmem, H.graph_at dmem] at outside
  rw [union_sdiff_distrib, union_sdiff_distrib, outside]

end HeightCoordinates
end
end Trefoil.FixedReturn
