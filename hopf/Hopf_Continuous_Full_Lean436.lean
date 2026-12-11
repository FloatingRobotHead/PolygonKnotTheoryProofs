import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Tactic
import Trefoil.DisplacedContraction
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import StandardTorusRadialMarks
import StandardTorusProfileExtension
import KnotAffineTransport
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.Instances.Matrix
import Trefoil.Statement
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Full continuous Hopf-triangle existence theorem, Lean 4.36.0.
Final declarations: continuous_hopf_triangles, continuous_hopf_six_points,
continuous_embeddings_hopf. See README.md for the exact statement and audit.
-/

/- Source module: HopfPositivePivot -/
/-!
The positive-coordinate pivot in Lemma 2 of the one-simplex manuscript.
This file proves finite scalar statements only; it does not assert the Hopf theorem.
-/

namespace Trefoil.Hopf

/-- Subtract a positive multiple of `d` from positive coordinates `p`, stopping
at the first zero coordinate. No assumption on the sum of the coordinates is needed. -/
theorem positive_coordinate_pivot {ι : Type*} [Fintype ι]
    (p d : ι → ℝ) (hp : ∀ i, 0 < p i) (hd : ∃ i, 0 < d i) :
    ∃ τ : ℝ, ∃ k : ι, 0 < τ ∧
      (∀ i, 0 ≤ p i - τ * d i) ∧ 0 < d k ∧ p k - τ * d k = 0 ∧
      (∀ i, 0 < d i → τ ≤ p i / d i) ∧
      ((∃ j, p j < d j) → τ < 1) := by
  classical
  let s := Finset.univ.filter (fun i => 0 < d i)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun i => p i / d i) hs
  have hkpos : 0 < d k := (Finset.mem_filter.mp hk).2
  let τ := p k / d k
  have hτ : 0 < τ := div_pos (hp k) hkpos
  have hratio (i : ι) (hi : 0 < d i) : τ ≤ p i / d i :=
    hmin i (by simp [s, hi])
  refine ⟨τ, k, hτ, ?_, hkpos, ?_, hratio, ?_⟩
  · intro i
    by_cases hi : 0 < d i
    · exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (hratio i hi))
    · have hmul : τ * d i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hτ.le (le_of_not_gt hi)
      linarith [hp i]
  · dsimp [τ]
    rw [div_mul_cancel₀ _ hkpos.ne', sub_self]
  · rintro ⟨j, hj⟩
    have hdj : 0 < d j := (hp j).trans hj
    exact (hratio j hdj).trans_lt ((div_lt_one hdj).mpr hj)

/-- The pivot applied to two barycentric coordinate vectors gives a strict
intermediate time at which every coordinate is nonnegative and one vanishes. -/
theorem first_boundary_coordinates {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∃ i, q i < 0) :
    ∃ τ : ℝ, ∃ k : ι, 0 < τ ∧ τ < 1 ∧
      (∀ i, 0 ≤ (1 - τ) * p i + τ * q i) ∧
      (1 - τ) * p k + τ * q k = 0 ∧ q k < 0 := by
  have hex : ∃ i, p i < p i - q i := by
    obtain ⟨i, hi⟩ := hq
    exact ⟨i, by linarith⟩
  obtain ⟨τ, k, ht, hnonneg, hk, hzero, _, hsmall⟩ :=
    positive_coordinate_pivot p (fun i => p i - q i) hp (by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, (hp i).trans hi⟩)
  have ht1 : τ < 1 := hsmall hex
  have identity (i : ι) :
      (1 - τ) * p i + τ * q i = p i - τ * (p i - q i) := by ring
  refine ⟨τ, k, ht, ht1, ?_, ?_, ?_⟩
  · intro i
    rw [identity]
    exact hnonneg i
  · rw [identity]
    exact hzero
  · have hpos : 0 < (1 - τ) * p k := mul_pos (by linarith) (hp k)
    have hz : (1 - τ) * p k + τ * q k = 0 := (identity k).trans hzero
    by_contra hn
    have hprod : 0 ≤ τ * q k := mul_nonneg ht.le (le_of_not_gt hn)
    linarith

end Trefoil.Hopf

/- Source module: HopfRadialHit -/
/-!
Continuous input interfaces and the arbitrary-center form of the existing radial theorem.
There is no Hopf-triangle existence theorem in this module.
-/

namespace Trefoil.Hopf
open Set Metric Topology

abbrev SourceCircle := AddCircle (1 : ℝ)

/-- No regularity beyond a topological embedding of the circle. -/
structure ContinuousRing where
  curve : SourceCircle → Space
  embedded : IsEmbedding curve

def ContinuousRing.carrier (K : ContinuousRing) : Set Space := range K.curve

theorem ContinuousRing.compact (K : ContinuousRing) : IsCompact K.carrier :=
  isCompact_range K.embedded.continuous

theorem ContinuousRing.nonempty (K : ContinuousRing) : K.carrier.Nonempty :=
  ⟨K.curve 0, ⟨0, rfl⟩⟩

/-- A concrete embedded sphere and two disjoint open sides partitioning its
complement. The two prescribed sets lie on opposite sides. The sphere itself
may be wild; no ambient extension of its parametrization is required. -/
def EmbeddedSphereSeparates (S T : Set Space) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ e : sphere (0 : Space) r → Space, IsEmbedding e ∧
    ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      U ∪ V = (range e)ᶜ ∧ S ⊆ U ∧ T ⊆ V

theorem embeddedSphereSeparates_symm {S T : Set Space}
    (h : EmbeddedSphereSeparates S T) : EmbeddedSphereSeparates T S := by
  obtain ⟨r, hr, e, he, U, V, hU, hV, hUV, hcover, hS, hT⟩ := h
  exact ⟨r, hr, e, he, V, U, hV, hU, hUV.symm,
    (union_comm V U).trans hcover, hT, hS⟩

/-- The ball-separation witness in the baseline produces an actual embedded
sphere separating the original sets. This is the direction needed for reuse. -/
theorem sphereSeparated_embeddedSphereSeparates {S T : Set Space}
    (h : SphereSeparated S T) : EmbeddedSphereSeparates S T := by
  obtain ⟨H, r, hr, hS, hT⟩ := h
  let e : sphere (0 : Space) r → Space := fun x => H.symm x
  let U : Set Space := H ⁻¹' ball 0 r
  let V : Set Space := H ⁻¹' (closedBall 0 r)ᶜ
  have he : IsEmbedding e :=
    H.symm.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range e = H ⁻¹' sphere 0 r := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp [e]
    · intro hx
      exact ⟨⟨H x, hx⟩, H.symm_apply_apply x⟩
  refine ⟨r, hr, e, he, U, V,
    isOpen_ball.preimage H.continuous,
    isClosed_closedBall.isOpen_compl.preimage H.continuous, ?_, ?_, hS, hT⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy (ball_subset_closedBall hx)
  · rw [hrange]
    ext x
    change (dist (H x) 0 < r ∨ ¬dist (H x) 0 ≤ r) ↔ ¬dist (H x) 0 = r
    constructor
    · rintro (hx | hx)
      · exact ne_of_lt hx
      · exact ne_of_gt (lt_of_not_ge hx)
    · intro hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr (not_le_of_gt hgt)

theorem not_sphereSeparated_of_no_embedded_separator {S T : Set Space}
    (h : ¬EmbeddedSphereSeparates S T) : ¬SphereSeparated S T :=
  fun hs => h (sphereSeparated_embeddedSphereSeparates hs)

/-- Separation pulls back through any ambient homeomorphism. -/
theorem sphereSeparated_pullback (F : Space ≃ₜ Space) {S T : Set Space}
    (h : SphereSeparated (F '' S) (F '' T)) : SphereSeparated S T := by
  obtain ⟨H, r, hr, hS, hT⟩ := h
  exact ⟨F.trans H, r, hr,
    fun x hx => hS (mem_image_of_mem F hx),
    fun x hx => hT (mem_image_of_mem F hx)⟩

/-- Lemma 1: the second set meets a half-open radial segment from any center
to the first set. Disjointness excludes the terminal parameter `1`. -/
theorem radial_hit_from_center {S T : Set Space}
    (hS : IsCompact S) (hT : IsClosed T) (hne : S.Nonempty)
    (apart : Disjoint S T) (nonsep : ¬SphereSeparated S T) (o : Space) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ t : ℝ,
      0 ≤ t ∧ t < 1 ∧ y = (1 - t) • o + t • x := by
  let F : Space ≃ₜ Space := Homeomorph.subRight o
  have hs' : IsCompact (F '' S) := hS.image F.continuous
  have ht' : IsClosed (F '' T) := F.isClosedMap _ hT
  have apart' : Disjoint (F '' S) (F '' T) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    exact Set.disjoint_left.mp apart hx ((F.injective (ex.trans ey.symm)).symm ▸ hy)
  have nonsep' : ¬SphereSeparated (F '' S) (F '' T) :=
    fun h => nonsep (sphereSeparated_pullback F h)
  have hit := radial_hit_of_nonsplit hs' ht' (hne.image F) apart' nonsep'
  rw [Set.disjoint_left] at hit
  push Not at hit
  obtain ⟨z, ⟨⟨t, w⟩, ⟨ht, hw⟩, hz⟩, hy⟩ := hit
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨y, hy, ey⟩ := hy
  have eq : t • (x - o) = y - o := hz.trans ey.symm
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro h
    have xy : x = y := by simpa [h] using eq
    exact Set.disjoint_left.mp apart hx (xy.symm ▸ hy))
  refine ⟨x, hx, y, hy, t, ht.1, ht1, ?_⟩
  calc
    y = t • (x - o) + o := by rw [eq]; module
    _ = (1 - t) • o + t • x := by module

theorem continuousRing_radial_hit (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier)
    (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier) (o : Space) :
    ∃ x ∈ A.carrier, ∃ y ∈ B.carrier, ∃ t : ℝ,
      0 ≤ t ∧ t < 1 ∧ y = (1 - t) • o + t • x :=
  radial_hit_from_center A.compact B.compact.isClosed A.nonempty apart
    (not_sphereSeparated_of_no_embedded_separator nonsplit) o

/-- The first convex-hull consequence in the manuscript, including lower
dimensional convex hulls. -/
theorem meets_intrinsicInterior_convexHull {S T : Set Space}
    (hS : IsCompact S) (hT : IsClosed T) (hne : S.Nonempty)
    (apart : Disjoint S T) (nonsep : ¬SphereSeparated S T) :
    (T ∩ intrinsicInterior ℝ (convexHull ℝ S)).Nonempty := by
  have hc : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  obtain ⟨o, ho⟩ := (hne.mono (subset_convexHull ℝ S)).intrinsicInterior hc
  obtain ⟨x, hx, y, hy, t, ht0, ht1, eq⟩ :=
    radial_hit_from_center hS hT hne apart nonsep o
  refine ⟨y, hy, ?_⟩
  by_cases ht : t = 0
  · have hy_eq : y = o := by simpa [ht] using eq
    rwa [hy_eq]
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    apply hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior ho
      (subset_intrinsicClosure (subset_convexHull ℝ S hx))
    exact ⟨1 - t, t, by linarith, htp, by ring, eq.symm⟩

theorem continuousRing_mutual_hull_interiors (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier)
    (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier) :
    (B.carrier ∩ intrinsicInterior ℝ (convexHull ℝ A.carrier)).Nonempty ∧
    (A.carrier ∩ intrinsicInterior ℝ (convexHull ℝ B.carrier)).Nonempty := by
  constructor
  · exact meets_intrinsicInterior_convexHull A.compact B.compact.isClosed A.nonempty apart
      (not_sphereSeparated_of_no_embedded_separator nonsplit)
  · apply meets_intrinsicInterior_convexHull B.compact A.compact.isClosed B.nonempty apart.symm
    apply not_sphereSeparated_of_no_embedded_separator
    exact fun h => nonsplit (embeddedSphereSeparates_symm h)

end Trefoil.Hopf

/- Source module: HopfFiniteSection -/
/-!
The finite scalar optimization underlying Lemma 11 of the one-simplex manuscript.
Affine-map and convex-hull instantiation is a separate geometric step.
-/

namespace Trefoil.Hopf
open Finset

/-- A positive weighted zero of both coordinates and a nonnegative weighted
zero of `height` with negative `value` force a chord section with positive
`value`. Weight normalization is unnecessary for this scalar implication. -/
theorem finite_section_coordinates {ι : Type*} [DecidableEq ι]
    (S R : Finset ι) (hSR : S ⊆ R) (weight witness height value : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < weight i) (hq : ∀ i ∈ S, 0 ≤ witness i)
    (hwh : ∑ i ∈ S, weight i * height i = 0)
    (hwv : ∑ i ∈ S, weight i * value i = 0)
    (hqh : ∑ i ∈ S, witness i * height i = 0)
    (hqv : ∑ i ∈ S, witness i * value i < 0)
    (hpositive : ∃ i ∈ R, 0 < height i) :
    ∃ u ∈ R, ∃ v ∈ S, 0 < height u ∧ height v ≤ 0 ∧
      (∀ i ∈ R, 0 < height i → value i / height i ≤ value u / height u) ∧
      0 < (height u * value v - height v * value u) / (height u - height v) := by
  classical
  let P := R.filter (fun i => 0 < height i)
  have hP : P.Nonempty := by
    obtain ⟨i, hi, hp⟩ := hpositive
    exact ⟨i, mem_filter.mpr ⟨hi, hp⟩⟩
  obtain ⟨u, hu, hmax⟩ := P.exists_max_image (fun i => value i / height i) hP
  have huR : u ∈ R := (mem_filter.mp hu).1
  have hup : 0 < height u := (mem_filter.mp hu).2
  let t := value u / height u
  let f := fun i => value i - t * height i
  have hmax' (i) (hi : i ∈ R) (hp : 0 < height i) : value i / height i ≤ t :=
    hmax i (mem_filter.mpr ⟨hi, hp⟩)
  have sum_identity (a : ι → ℝ) :
      ∑ i ∈ S, a i * f i =
        (∑ i ∈ S, a i * value i) - t * (∑ i ∈ S, a i * height i) := by
    simp only [f, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    ring
  have hqf : ∑ i ∈ S, witness i * f i < 0 := by
    rw [sum_identity, hqh, mul_zero, sub_zero]
    exact hqv
  have hwf : ∑ i ∈ S, weight i * f i = 0 := by
    rw [sum_identity, hwv, hwh, mul_zero, sub_zero]
  have hnegative : ∃ i ∈ S, f i < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ ∑ i ∈ S, witness i * f i :=
      sum_nonneg (fun i hi => mul_nonneg (hq i hi) (h i hi))
    linarith
  obtain ⟨j, hj, hjf⟩ := hnegative
  have hjprod : weight j * f j ≠ 0 :=
    (mul_neg_of_pos_of_neg (hw j hj) hjf).ne
  obtain ⟨v, hv, hvprod⟩ := exists_pos_of_sum_zero_of_exists_nonzero
    (fun i => weight i * f i) hwf ⟨j, hj, hjprod⟩
  have hvf : 0 < f v := (mul_pos_iff_of_pos_left (hw v hv)).mp hvprod
  have hvh : height v ≤ 0 := by
    by_contra! h
    have hle : value v ≤ t * height v :=
      (div_le_iff₀ h).mp (hmax' v (hSR hv) h)
    dsimp [f] at hvf
    linarith
  refine ⟨u, huR, v, hv, hup, hvh, hmax', ?_⟩
  have hden : 0 < height u - height v := by linarith
  have hnum : height u * value v - height v * value u = height u * f v := by
    dsimp [f, t]
    field_simp
  rw [hnum]
  exact div_pos (mul_pos hup hvf) hden

end Trefoil.Hopf

/- Source module: HopfReversePair -/
/-!
The compact limiting argument used to obtain a reverse pair in Lemma 6.
Only the source pair is extracted; no convergence of interpolation weights is assumed.
-/

namespace Trefoil.Hopf
open Set Filter Topology

theorem sameRay_of_tendsto {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} [NeBot l] {v w : α → E} {a b : E}
    (hv : Tendsto v l (𝓝 a)) (hw : Tendsto w l (𝓝 b))
    (hray : ∀ᶠ i in l, SameRay ℝ (v i) (w i)) : SameRay ℝ a b := by
  apply sameRay_iff_norm_smul_eq.mpr
  exact tendsto_nhds_unique_of_eventuallyEq (hv.norm.smul hw) (hw.norm.smul hv)
    (hray.mono fun _ h => h.norm_smul_eq)

/-- Every prescribed nonzero direction occurs as a positive displacement from
the first compact set to the second. The proof follows the oblique-center
sequence in the manuscript and keeps both endpoints on the original sets. -/
theorem reverse_pair_in_direction {S T : Set Space}
    (hS : IsCompact S) (hT : IsCompact T) (hne : S.Nonempty)
    (apart : Disjoint S T) (nonsep : ¬SphereSeparated S T)
    (o u : Space) (hu : u ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ c : ℝ, 0 < c ∧ y - x = c • u := by
  classical
  have hits (n : ℕ) := radial_hit_from_center hS hT.isClosed hne apart nonsep
    (o + ((n : ℝ) + 1) • u)
  choose x hx y hy t ht0 ht1 heq using hits
  let v (n : ℕ) := u + (1 / ((n : ℝ) + 1)) • (o - x n)
  have hray (n : ℕ) : SameRay ℝ (v n) (y n - x n) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hc : 0 < (1 - t n) * ((n : ℝ) + 1) := mul_pos (by linarith [ht1 n]) hn
    have hid : ((1 - t n) * ((n : ℝ) + 1)) • v n = y n - x n := by
      dsimp [v]
      rw [smul_add, smul_smul]
      have hcancel : ((1 - t n) * ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) = 1 - t n := by
        field_simp
      rw [hcancel, heq n]
      module
    rw [← hid]
    exact SameRay.sameRay_pos_smul_right _ hc
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (hS.prod hT).tendsto_subseq
    (x := fun n => (x n, y n)) (fun n => ⟨hx n, hy n⟩)
  have hxlim : Tendsto (fun n => x (φ n)) atTop (𝓝 z.1) := by
    simpa only [Function.comp_def] using (continuous_fst.tendsto z).comp hlim
  have hylim : Tendsto (fun n => y (φ n)) atTop (𝓝 z.2) := by
    simpa only [Function.comp_def] using (continuous_snd.tendsto z).comp hlim
  have hinv : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hvlim : Tendsto (fun n => v (φ n)) atTop (𝓝 u) := by
    simpa only [v, zero_smul, add_zero] using
      (tendsto_const_nhds (x := u)).add
        (hinv.smul ((tendsto_const_nhds (x := o)).sub hxlim))
  have hdiff : z.2 - z.1 ≠ 0 := by
    intro h
    exact Set.disjoint_left.mp apart hz.1 (sub_eq_zero.mp h ▸ hz.2)
  have hfinal : SameRay ℝ u (z.2 - z.1) :=
    sameRay_of_tendsto hvlim (hylim.sub hxlim) (Eventually.of_forall fun n => hray (φ n))
  obtain ⟨c, hc, he⟩ := hfinal.exists_pos_left hu hdiff
  exact ⟨z.1, hz.1, z.2, hz.2, c, hc, he.symm⟩

end Trefoil.Hopf

/- Source module: HopfRadialNormalization -/
namespace Trefoil.Hopf
open Set Filter Topology Diagram Diagram.TwoStrand
noncomputable section

def radialCurve (ρ : Plane → ℝ) : Set Plane :=
  {p | ∃ u : Plane, ‖u‖ = 1 ∧ p = ρ u • u}

def positiveAxis : Plane := (1, 0)

theorem positiveAxis_norm : ‖positiveAxis‖ = 1 := by
  norm_num [positiveAxis, Prod.norm_def]

theorem mapPlane_fixed_ray {ε : ℝ} (he : 0 < ε)
    (a b c d : Plane → ℝ) (ha : ∀ u, 0 < a u) (hab : ∀ u, a u ≤ b u)
    {e : Plane} (heunit : ‖e‖ = 1) (hac : a e = c e) (hbd : b e = d e)
    {r : ℝ} (hr : 0 ≤ r) : mapPlane ε a b c d (r • e) = r • e := by
  have hn : ‖r • e‖ = r := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, heunit]
  by_cases hsmall : r ≤ ε
  · dsimp only [mapPlane, liftRadius]
    rw [hn, max_eq_left hsmall, max_eq_left (sub_nonpos.mpr hsmall),
      rayMap_low (hab _) (ha _).le]
    simp [he.ne']
  · have her : ε ≤ r := (lt_of_not_ge hsmall).le
    have hrp : 0 < r := he.trans_le her
    have hdir : direction ε (r • e) = e := by
      simp [direction, hn, max_eq_right her, smul_smul, hrp.ne']
    dsimp only [mapPlane]
    rw [hdir, ← hac, ← hbd]
    unfold liftRadius
    rw [hn, rayMap_id (ha e) (hab e), max_eq_right her,
      max_eq_right (sub_nonneg.mpr her)]
    simp [hrp.ne']

/-- An actual ambient motion for radial curves, with endpoint fixation of any
ray on which the source and target radial lengths agree. -/
theorem radial_curve_motion (ρ σ : Plane → ℝ)
    (hρc : ∀ p ≠ 0, ContinuousAt ρ p) (hσc : ∀ p ≠ 0, ContinuousAt σ p)
    (hρp : ∀ p ≠ 0, 0 < ρ p) (hσp : ∀ p ≠ 0, 0 < σ p) :
    ∃ F : Plane → Plane,
      (∀ S : Set Space, AmbientIsotopic S
        ((fun x => liftPoint (F (planar x)) (x 2)) '' S)) ∧
      F '' radialCurve ρ = radialCurve σ ∧
      ∀ e : Plane, ‖e‖ = 1 → ρ e = σ e → ∀ r : ℝ, 0 ≤ r → F (r • e) = r • e := by
  obtain ⟨ε, hε, A, B, C, D, hA, hC, hAB, hCD, hcoll, hunit⟩ :=
    extend_marks ρ ρ σ σ hρc hρc hσc hσc hρp hσp
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => by simp)
  let F := mapPlane ε A B C D
  have hmark (e : Plane) (he : ‖e‖ = 1) : F (ρ e • e) = σ e • e := by
    obtain ⟨a0, _, c0, _⟩ := hunit e he
    rw [← a0, ← c0]
    exact (mapPlane_marks hε A B C D he (hA e) (hAB e) (hcoll e).mp).1
  refine ⟨F, radial_ambient_motion hε A B C D hA hC hAB hCD hcoll, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, hmark u hu⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨ρ u • u, ⟨u, hu, rfl⟩, hmark u hu⟩
  · intro e he hsame r hr
    obtain ⟨a0, b0, c0, d0⟩ := hunit e he
    have hac : A e = C e := by linarith
    have hbd : B e = D e := by linarith
    exact mapPlane_fixed_ray hε A B C D hA hAB he hac hbd hr

def toComplex (p : Plane) : ℂ := ⟨p.1, p.2⟩
def circleRadius (p : Plane) : ℝ := ‖p‖ / ‖toComplex p‖
def planarCircle : Set Plane := range (fun t : ℝ => (Real.cos t, Real.sin t))

theorem toComplex_ne_zero {p : Plane} (hp : p ≠ 0) : toComplex p ≠ 0 := by
  intro h
  apply hp
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem circleRadius_continuous {p : Plane} (hp : p ≠ 0) : ContinuousAt circleRadius p := by
  have hc : Continuous toComplex := by
    have h : Continuous (fun p : Plane => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    convert! h using 1
    funext p
    apply Complex.ext <;> simp [toComplex]
  exact continuous_norm.continuousAt.div hc.norm.continuousAt (norm_ne_zero_iff.mpr (toComplex_ne_zero hp))

theorem circleRadius_pos {p : Plane} (hp : p ≠ 0) : 0 < circleRadius p :=
  div_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr (toComplex_ne_zero hp))

theorem circleRadius_axis : circleRadius positiveAxis = 1 := by
  norm_num [circleRadius, positiveAxis, toComplex, Prod.norm_def, Complex.norm_def, Complex.normSq]

theorem radialCurve_circleRadius : radialCurve circleRadius = planarCircle := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hn : u ≠ 0 := by intro h; simp [h] at hu
    refine ⟨Complex.arg (toComplex u), ?_⟩
    ext
    · change Real.cos (toComplex u).arg = (circleRadius u • u).1
      rw [Complex.cos_arg (toComplex_ne_zero hn)]
      simp [circleRadius, hu, toComplex, div_eq_mul_inv, mul_comm]
    · simp [circleRadius, hu, Complex.sin_arg, toComplex, div_eq_mul_inv, mul_comm]
  · rintro ⟨t, rfl⟩
    let p : Plane := (Real.cos t, Real.sin t)
    have hcomplex : ‖toComplex p‖ = 1 := by
      rw [Complex.norm_def]
      have hsq : Complex.normSq (toComplex p) = 1 := by
        simpa [Complex.normSq, toComplex, p, pow_two] using Real.cos_sq_add_sin_sq t
      rw [hsq, Real.sqrt_one]
    have hp : p ≠ 0 := by
      intro hz
      have hc : toComplex p = 0 := by rw [hz]; rfl
      rw [hc, norm_zero] at hcomplex
      norm_num at hcomplex
    have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let u := ‖p‖⁻¹ • p
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnp.ne']
    have hcu : toComplex u = (‖p‖⁻¹ : ℝ) • toComplex p := by
      apply Complex.ext <;> simp [toComplex, u]
    have hnu : ‖toComplex u‖ = ‖p‖⁻¹ := by
      rw [hcu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), hcomplex, mul_one]
    refine ⟨u, hu, ?_⟩
    change p = circleRadius u • u
    simp [circleRadius, hu, hnu, u, smul_smul, hnp.ne']

def redPoint (p : Plane) : Space := liftPoint p 0
def blueSwap (x : Space) : Space := !₂[1 - x 0, x 2, x 1]

theorem blueSwap_involutive (x : Space) : blueSwap (blueSwap x) = x := by
  ext i
  fin_cases i <;> simp [blueSwap]

def blueSwapHomeomorph : Space ≃ₜ Space where
  toFun := blueSwap
  invFun := blueSwap
  left_inv := blueSwap_involutive
  right_inv := blueSwap_involutive
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [blueSwap, Function.comp_def] <;> fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [blueSwap, Function.comp_def] <;> fun_prop

theorem blueSwap_image_twice (S : Set Space) : blueSwap '' (blueSwap '' S) = S := by
  rw [image_image]
  simp only [blueSwap_involutive, image_id']

def blueCircle : Set Space := range (fun t : ℝ => !₂[1 + Real.cos t, 0, Real.sin t])
def standardHopf : Set Space := roundCircle ∪ blueCircle

theorem redPoint_circle : redPoint '' planarCircle = roundCircle := by
  rw [planarCircle, ← range_comp]
  rfl

theorem blueSwap_roundCircle : blueSwap '' roundCircle = blueCircle := by
  rw [roundCircle, ← range_comp]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Real.pi - t, ?_⟩
    ext i
    fin_cases i <;> simp [blueSwap, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring
  · rintro ⟨t, rfl⟩
    refine ⟨Real.pi - t, ?_⟩
    ext i
    fin_cases i <;> simp [blueSwap, Real.cos_pi_sub, Real.sin_pi_sub]

/-- Rounding the red component preserves every point of the transverse
nonnegative half-plane at the endpoint, and acts on the whole union. -/
theorem round_red_with_spectator (ρ : Plane → ℝ)
    (hρc : ∀ p ≠ 0, ContinuousAt ρ p) (hρp : ∀ p ≠ 0, 0 < ρ p)
    (haxis : ρ positiveAxis = 1) (T : Set Space)
    (hT : ∀ x ∈ T, 0 ≤ x 0 ∧ x 1 = 0) :
    AmbientIsotopic ((redPoint '' radialCurve ρ) ∪ T) (roundCircle ∪ T) := by
  obtain ⟨F, hmotion, himage, hfix⟩ := radial_curve_motion ρ circleRadius hρc
    (fun _ hp => circleRadius_continuous hp) hρp (fun _ hp => circleRadius_pos hp)
  let G : Space → Space := fun x => liftPoint (F (planar x)) (x 2)
  have fixed (x : Space) (hx : x ∈ T) : G x = x := by
    obtain ⟨hx0, hx1⟩ := hT x hx
    have hp : planar x = (x 0) • positiveAxis := by
      ext <;> simp [planar, positiveAxis, hx1]
    dsimp [G]
    rw [hp, hfix positiveAxis positiveAxis_norm (haxis.trans circleRadius_axis.symm) _ hx0]
    ext i
    fin_cases i <;> simp [liftPoint, positiveAxis, hx1]
  have red : G '' (redPoint '' radialCurve ρ) = roundCircle := by
    rw [image_image]
    have hg : (fun x => G (redPoint x)) = redPoint ∘ F := by
      funext x
      simp [G, redPoint, planar, liftPoint, Function.comp_def]
    rw [hg, image_comp, himage, radialCurve_circleRadius, redPoint_circle]
  have ht : G '' T = T := by
    simpa using image_congr (g := id) fixed
  have motion := hmotion ((redPoint '' radialCurve ρ) ∪ T)
  change AmbientIsotopic _ (G '' _) at motion
  rwa [image_union, red, ht] at motion

/-- The two radial motions give exactly the specified Hopf union, for radial
curves in supporting-edge coordinates. This is an actual ambient isotopy of
the entire union, not separate componentwise equivalences. -/
theorem hopf_of_radial_profiles (ρ σ : Plane → ℝ)
    (hρc : ∀ p ≠ 0, ContinuousAt ρ p) (hσc : ∀ p ≠ 0, ContinuousAt σ p)
    (hρp : ∀ p ≠ 0, 0 < ρ p) (hσp : ∀ p ≠ 0, 0 < σ p)
    (hρaxis : ρ positiveAxis = 1) (hσaxis : σ positiveAxis = 1)
    (hσside : ∀ p ∈ radialCurve σ, p.1 ≤ 1) :
    AmbientIsotopic ((redPoint '' radialCurve ρ) ∪
      (blueSwap '' (redPoint '' radialCurve σ))) standardHopf := by
  have first := round_red_with_spectator ρ hρc hρp hρaxis
    (blueSwap '' (redPoint '' radialCurve σ)) (by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      constructor
      · change 0 ≤ 1 - p.1
        linarith [hσside p hp]
      · rfl)
  have second := round_red_with_spectator σ hσc hσp hσaxis
    (blueSwap '' roundCircle) (by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      constructor
      · change 0 ≤ 1 - Real.cos t
        linarith [Real.cos_le_one t]
      · rfl)
  have second' := second.conjugate blueSwapHomeomorph
  change AmbientIsotopic (blueSwap '' _) (blueSwap '' _) at second'
  simp only [image_union, blueSwap_image_twice] at second'
  rw [union_comm (blueSwap '' (redPoint '' radialCurve σ)),
    union_comm (blueSwap '' roundCircle), blueSwap_roundCircle] at second'
  exact first.trans second'

end
end Trefoil.Hopf

/- Source module: HopfConvexNormalization -/
namespace Trefoil.Hopf
open Set Filter Topology Diagram
noncomputable section

def diskRadius (K : Set Plane) (p : Plane) : ℝ := ‖p‖ / gauge K p

theorem disk_gauge_pos {K : Set Plane} (hb : Bornology.IsBounded K)
    (h0 : K ∈ 𝓝 0) {p : Plane} (hp : p ≠ 0) : 0 < gauge K p :=
  (gauge_pos (absorbent_nhds_zero h0) ((NormedSpace.isVonNBounded_iff ℝ).mpr hb)).mpr hp

theorem diskRadius_positive {K : Set Plane} (hb : Bornology.IsBounded K)
    (h0 : K ∈ 𝓝 0) {p : Plane} (hp : p ≠ 0) : 0 < diskRadius K p :=
  div_pos (norm_pos_iff.mpr hp) (disk_gauge_pos hb h0 hp)

theorem diskRadius_continuous {K : Set Plane} (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (h0 : K ∈ 𝓝 0) {p : Plane} (hp : p ≠ 0) :
    ContinuousAt (diskRadius K) p :=
  continuous_norm.continuousAt.div (continuous_gauge hc h0).continuousAt
    (disk_gauge_pos hb h0 hp).ne'

theorem radialCurve_diskRadius {K : Set Plane} (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (h0 : K ∈ 𝓝 0) : radialCurve (diskRadius K) = frontier K := by
  ext p
  rw [← gauge_eq_one_iff_mem_frontier hc h0]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hn : u ≠ 0 := by intro h; simp [h] at hu
    rw [gauge_smul_of_nonneg (diskRadius_positive hb h0 hn).le]
    change diskRadius K u * gauge K u = 1
    rw [diskRadius, div_mul_cancel₀ _ (disk_gauge_pos hb h0 hn).ne', hu]
  · intro hgp
    have hp : p ≠ 0 := by intro h; simp [h, gauge_zero] at hgp
    have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let u := ‖p‖⁻¹ • p
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnp.ne']
    have hgu : gauge K u = ‖p‖⁻¹ := by
      rw [show u = ‖p‖⁻¹ • p from rfl, gauge_smul_of_nonneg (inv_nonneg.mpr hnp.le), hgp]
      simp
    refine ⟨u, hu, ?_⟩
    simp [diskRadius, hu, hgu, u, smul_smul, hnp.ne']

theorem diskRadius_axis {K : Set Plane} (hc : Convex ℝ K) (h0 : K ∈ 𝓝 0)
    (he : positiveAxis ∈ frontier K) : diskRadius K positiveAxis = 1 := by
  rw [diskRadius, positiveAxis_norm, (gauge_eq_one_iff_mem_frontier hc h0).mpr he, div_one]

/-- The two-motion Hopf recognition theorem for compact convex planar disks
in supporting-edge coordinates. This includes triangular disks. -/
theorem hopf_of_normalized_convex_disks (K L : Set Plane)
    (hK : IsCompact K) (hL : IsCompact L) (hKc : Convex ℝ K) (hLc : Convex ℝ L)
    (hK0 : K ∈ 𝓝 0) (hL0 : L ∈ 𝓝 0)
    (hKe : positiveAxis ∈ frontier K) (hLe : positiveAxis ∈ frontier L)
    (hLside : ∀ p ∈ L, p.1 ≤ 1) :
    AmbientIsotopic ((redPoint '' frontier K) ∪
      (blueSwap '' (redPoint '' frontier L))) standardHopf := by
  have result := hopf_of_radial_profiles (diskRadius K) (diskRadius L)
    (fun _ hp => diskRadius_continuous hK.isBounded hKc hK0 hp)
    (fun _ hp => diskRadius_continuous hL.isBounded hLc hL0 hp)
    (fun _ hp => diskRadius_positive hK.isBounded hK0 hp)
    (fun _ hp => diskRadius_positive hL.isBounded hL0 hp)
    (diskRadius_axis hKc hK0 hKe) (diskRadius_axis hLc hL0 hLe) (by
      intro p hp
      rw [radialCurve_diskRadius hL.isBounded hLc hL0] at hp
      exact hLside p (hL.isClosed.closure_eq ▸ frontier_subset_closure hp))
  simpa only [radialCurve_diskRadius hK.isBounded hKc hK0,
    radialCurve_diskRadius hL.isBounded hLc hL0] using result

end
end Trefoil.Hopf

/- Source module: HopfAffineNormalization -/
namespace Trefoil.Hopf
open Set Matrix Topology
noncomputable section

open private matrix_path reflect coord from AffineHexagonType

private def ambientFamilyHomeomorph (f g : Time → Space → Space)
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (hfg : ∀ t, Function.LeftInverse (g t) (f t))
    (hgf : ∀ t, Function.RightInverse (g t) (f t)) (t : Time) : Space ≃ₜ Space where
  toFun := f t
  invFun := g t
  left_inv := hfg t
  right_inv := hgf t
  continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := cg.comp (continuous_const.prodMk continuous_id)

private theorem ambient_family_after (H : Time → Space ≃ₜ Space)
    (cf : Continuous (fun z : Time × Space => H z.1 z.2))
    (ci : Continuous (fun z : Time × Space => (H z.1).symm z.2))
    (R : Space ≃ₜ Space) (h0 : ∀ x, H 0 (R x) = x) (S : Set Space) :
    AmbientIsotopic S ((H 1) '' (R '' S)) := by
  refine ⟨fun t => R.trans (H t),
    cf.comp (continuous_fst.prodMk (R.continuous.comp continuous_snd)),
    R.symm.continuous.comp ci, h0, ?_⟩
  exact (image_image (H 1) R S).symm

set_option maxHeartbeats 1600000 in
/-- The local matrix path in the baseline gives an ambient isotopy for any
set, rather than only for embedded hexagons. -/
theorem affine_image_up_to_reflection (E : Space ≃ᵃ[ℝ] Space) (S : Set Space) :
    ∃ m : Bool, AmbientIsotopic S (E '' (AffineHexagon.mirrorPoint m '' S)) := by
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let L := (C.symm.toLinearEquiv.trans E.linear).trans C.toLinearEquiv
  let A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' L.toLinearMap
  have act (p : Fin 3 → ℝ) : A *ᵥ p = L p :=
    congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => f p)
      (Matrix.toLin'_toMatrix' L.toLinearMap)
  have inj : Function.Injective A.mulVec := by
    intro x y h
    exact L.injective ((act x).symm.trans (h.trans (act y)))
  have det : A.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp inj))
  obtain ⟨m, F, cf, f0, f1, fd⟩ := matrix_path A det
  have units (t : Time) : IsUnit (F t).det := isUnit_iff_ne_zero.mpr (fd t)
  have ci : Continuous (fun t => (F t)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (continuousAt_matrix_inv (F t) ?_).comp cf.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_id.inv₀ (fd t)
  let f (t : Time) (x : Space) := C.symm (F t *ᵥ C x) + (t : ℝ) • E 0
  let g (t : Time) (y : Space) := C.symm ((F t)⁻¹ *ᵥ C (y - (t : ℝ) • E 0))
  have hfg (t : Time) (x : Space) : g t (f t x) = x := by
    simp only [f, g, add_sub_cancel_right, C.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (units t), Matrix.one_mulVec, C.symm_apply_apply]
  have hgf (t : Time) (y : Space) : f t (g t y) = y := by
    simp only [f, g, C.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (units t), Matrix.one_mulVec, C.symm_apply_apply,
      sub_add_cancel]
  have cforward : Continuous (fun z : Time × Space => f z.1 z.2) := by
    exact (C.symm.continuous.comp ((cf.comp continuous_fst).matrix_mulVec
      (C.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have cinverse : Continuous (fun z : Time × Space => g z.1 z.2) := by
    exact C.symm.continuous.comp ((ci.comp continuous_fst).matrix_mulVec
      (C.continuous.comp (continuous_snd.sub
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))))
  let H := ambientFamilyHomeomorph f g cforward cinverse hfg hgf
  have first (x : Space) : H 0 x = AffineHexagon.mirrorPoint m x := by
    change C.symm (F 0 *ᵥ C x) + (0 : ℝ) • E 0 = _
    rw [f0, zero_smul, add_zero]
    ext i
    fin_cases i <;> cases m <;>
      simp [reflect, mulVec_diagonal, C, AffineHexagon.mirrorPoint]
  have last (x : Space) : H 1 x = E x := by
    change C.symm (F 1 *ᵥ C x) + (1 : ℝ) • E 0 = _
    rw [f1, act, one_smul]
    change C.symm (C (E.linear (C.symm (C x)))) + E 0 = E x
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact (affine_formula E x).symm
  let R := AffineHexagon.mirrorHomeomorph m
  have startH (x : Space) : H 0 (R x) = x :=
    (first (R x)).trans (R.symm_apply_apply x)
  have h := ambient_family_after H cforward cinverse R startH S
  rw [show (H 1 : Space → Space) = E from funext last] at h
  exact ⟨m, h⟩

theorem mirror_standardHopf (m : Bool) : AffineHexagon.mirrorPoint m '' standardHopf = standardHopf := by
  cases m
  · have h : AffineHexagon.mirrorPoint false = id := by
      funext x; ext i; fin_cases i <;> simp [AffineHexagon.mirrorPoint]
    rw [h, image_id]
  · rw [standardHopf, image_union]
    have hr : AffineHexagon.mirrorPoint true '' roundCircle = roundCircle := by
      rw [roundCircle, ← range_comp]
      apply congrArg range
      funext t; ext i
      fin_cases i <;> simp [AffineHexagon.mirrorPoint, Function.comp_def]
    have hb : AffineHexagon.mirrorPoint true '' blueCircle = blueCircle := by
      rw [blueCircle, ← range_comp]
      ext x
      constructor <;> rintro ⟨t, rfl⟩ <;> refine ⟨-t, ?_⟩ <;>
        ext i <;> fin_cases i <;> simp [AffineHexagon.mirrorPoint, Function.comp_def]
    rw [hr, hb]

theorem affine_standardHopf (E : Space ≃ᵃ[ℝ] Space) :
    AmbientIsotopic standardHopf (E '' standardHopf) := by
  obtain ⟨m, h⟩ := affine_image_up_to_reflection E standardHopf
  rwa [mirror_standardHopf] at h

theorem continuous_affine_space_equiv (E : Space ≃ᵃ[ℝ] Space) : Continuous E := by
  have h := E.linear.toContinuousLinearEquiv.continuous.add (continuous_const (y := E 0))
  convert! h using 1
  funext x
  exact affine_formula E x

def affineSpaceHomeomorph (E : Space ≃ᵃ[ℝ] Space) : Space ≃ₜ Space where
  toEquiv := E.toEquiv
  continuous_toFun := continuous_affine_space_equiv E
  continuous_invFun := continuous_affine_space_equiv E.symm

theorem affine_hopf {S : Set Space} (h : AmbientIsotopic S standardHopf)
    (E : Space ≃ᵃ[ℝ] Space) : AmbientIsotopic (E '' S) standardHopf := by
  have moved := h.conjugate (affineSpaceHomeomorph E)
  exact moved.trans (affine_standardHopf E).symm

theorem hopf_of_affine_convex_disks (E : Space ≃ᵃ[ℝ] Space) (K L : Set Diagram.Plane)
    (hK : IsCompact K) (hL : IsCompact L) (hKc : Convex ℝ K) (hLc : Convex ℝ L)
    (hK0 : K ∈ 𝓝 0) (hL0 : L ∈ 𝓝 0)
    (hKe : positiveAxis ∈ frontier K) (hLe : positiveAxis ∈ frontier L)
    (hLside : ∀ p ∈ L, p.1 ≤ 1) :
    AmbientIsotopic (E '' ((redPoint '' frontier K) ∪
      (blueSwap '' (redPoint '' frontier L)))) standardHopf :=
  affine_hopf (hopf_of_normalized_convex_disks K L hK hL hKc hLc hK0 hL0 hKe hLe hLside) E

end
end Trefoil.Hopf

/- Source module: HopfCrossingCertificate -/
namespace Trefoil.Hopf
open Set
noncomputable section

def det3 (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

theorem continuous_det3 : Continuous (fun p : Space × Space × Space => det3 p.1 p.2.1 p.2.2) := by
  unfold det3
  fun_prop

/-- Denominator-free Cramer identity, with the manuscript's exact signs. -/
theorem crossing_cramer (a b c d v : Space) :
    det3 (b-a) (d-c) v • a + det3 (c-a) (d-c) v • (b-a) =
      det3 (b-a) (d-c) v • c + (-det3 (b-a) (c-a) v) • (d-c) +
        det3 (b-a) (d-c) (a-c) • v := by
  ext i
  fin_cases i <;>
    simp [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring

def inOpenBase (a b p : Space) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = (1-t) • a + t • b

def inPositiveTriangle (a b c p : Space) : Prop :=
  ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α+β+γ=1 ∧ p=α • a+β • b+γ • c

/-- The ten polynomial inequalities printed in the one-simplex manuscript. -/
def CrossingCertificate (a b c d z q : Space) : Prop :=
  let r := b-a
  let s := d-c
  let Δ := det3 r s (a-c)
  let DB := det3 r s (q-c)
  let DR := det3 r s (z-a)
  let NB := det3 (c-a) s (q-c)
  let NR := det3 (c-a) s (z-a)
  let MB := -det3 r (c-a) (q-c)
  let MR := -det3 r (c-a) (z-a)
  0 < NB*DB ∧ 0 < MR*DR ∧
  0 < (DB-NB)*DB ∧ 0 < (DR-MR)*DR ∧
  0 < MB*DB ∧ 0 < NR*DR ∧
  0 < Δ*DB ∧ 0 < (-Δ)*DR ∧
  0 < (DB-MB-Δ)*DB ∧ 0 < (DR-NR+Δ)*DR

theorem ratio_positive {a b : ℝ} (h : 0 < a*b) : 0 < a/b := by
  rcases mul_pos_iff.mp h with h | h
  · exact div_pos h.1 h.2
  · exact div_pos_of_neg_of_neg h.1 h.2

theorem ratio_less_one {a b : ℝ} (hb : b ≠ 0) (h : 0 < (b-a)*b) : a/b < 1 := by
  have hpos := ratio_positive h
  rw [sub_div, div_self hb] at hpos
  linarith

/-- The exact crossing certificate produces the two mutual strict base/disk
piercings. Nondegeneracy and ambient Hopf recognition are separate geometric
consequences; neither is assumed in this theorem. -/
theorem crossing_certificate_piercings (a b c d z q : Space)
    (h : CrossingCertificate a b c d z q) :
    ∃ p r : Space,
      inOpenBase a b p ∧ inPositiveTriangle c d q p ∧
      inOpenBase c d r ∧ inPositiveTriangle a b z r := by
  let Δ := det3 (b-a) (d-c) (a-c)
  let DB := det3 (b-a) (d-c) (q-c)
  let DR := det3 (b-a) (d-c) (z-a)
  let NB := det3 (c-a) (d-c) (q-c)
  let NR := det3 (c-a) (d-c) (z-a)
  let MB := -det3 (b-a) (c-a) (q-c)
  let MR := -det3 (b-a) (c-a) (z-a)
  obtain ⟨hNB, hMR, hNBl, hMRl, hMB, hNR, hΔB, hΔR, hBrest, hRrest⟩ := h
  have hDB : DB ≠ 0 := by intro hz; change 0 < NB*DB at hNB; simp [hz] at hNB
  have hDR : DR ≠ 0 := by intro hz; change 0 < MR*DR at hMR; simp [hz] at hMR
  have hB : a + (NB/DB) • (b-a) = c + (MB/DB) • (d-c) + (Δ/DB) • (q-c) := by
    have h0 := congrArg (fun x : Space => DB⁻¹ • x) (crossing_cramer a b c d (q-c))
    change DB⁻¹ • (DB • a + NB • (b-a)) =
      DB⁻¹ • (DB • c + MB • (d-c) + Δ • (q-c)) at h0
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ hDB, one_smul,
      ← div_eq_inv_mul] using h0
  have hR : a + (NR/DR) • (b-a) = c + (MR/DR) • (d-c) + (Δ/DR) • (z-a) := by
    have h0 := congrArg (fun x : Space => DR⁻¹ • x) (crossing_cramer a b c d (z-a))
    change DR⁻¹ • (DR • a + NR • (b-a)) =
      DR⁻¹ • (DR • c + MR • (d-c) + Δ • (z-a)) at h0
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ hDR, one_smul,
      ← div_eq_inv_mul] using h0
  refine ⟨a + (NB/DB) • (b-a), c + (MR/DR) • (d-c), ?_, ?_, ?_, ?_⟩
  · exact ⟨NB/DB, ratio_positive hNB, ratio_less_one hDB hNBl, by module⟩
  · refine ⟨1-MB/DB-Δ/DB, MB/DB, Δ/DB, ?_, ratio_positive hMB, ratio_positive hΔB,
      by ring, ?_⟩
    · have hpos := ratio_positive hBrest
      change 0 < (DB-MB-Δ)/DB at hpos
      simpa [sub_div, div_self hDB] using hpos
    · rw [hB]
      module
  · exact ⟨MR/DR, ratio_positive hMR, ratio_less_one hDR hMRl, by module⟩
  · refine ⟨1-NR/DR+Δ/DR, NR/DR, -Δ/DR, ?_, ratio_positive hNR,
      ratio_positive hΔR, by ring, ?_⟩
    · have hpos := ratio_positive hRrest
      change 0 < (DR-NR+Δ)/DR at hpos
      simpa [add_div, sub_div, div_self hDR] using hpos
    · calc
        c + (MR/DR) • (d-c) = (a + (NR/DR) • (b-a)) - (Δ/DR) • (z-a) := by
          rw [hR]; module
        _ = _ := by module

def CrossingCore (a b c d z q : Space) : Prop :=
  let r := b-a
  let s := d-c
  let Δ := det3 r s (a-c)
  let DB := det3 r s (q-c)
  let DR := det3 r s (z-a)
  let NB := det3 (c-a) s (q-c)
  let NR := det3 (c-a) s (z-a)
  let MB := -det3 r (c-a) (q-c)
  let MR := -det3 r (c-a) (z-a)
  0 < NB*DB ∧ 0 < MR*DR ∧
  0 < (DB-NB)*DB ∧ 0 < (DR-MR)*DR ∧
  0 < MB*DB ∧ 0 < NR*DR ∧
  0 < (DB-MB-Δ)*DB ∧ 0 < (DR-NR+Δ)*DR ∧ DB*DR < 0

theorem crossing_core_open :
    IsOpen {p : Fin 6 → Space | CrossingCore (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)} := by
  unfold CrossingCore
  simp only [ofPred_and]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt
  all_goals first | exact continuous_const | (unfold det3; fun_prop)

theorem crossing_core_certificate (a b c d z q : Space)
    (hc : CrossingCore a b c d z q)
    (hside : det3 (b-a) (d-c) (a-c) * det3 (b-a) (d-c) (z-a) < 0) :
    CrossingCertificate a b c d z q := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hc
  refine ⟨h1,h2,h3,h4,h5,h6,?_,?_,h7,h8⟩
  · rcases mul_neg_iff.mp h9 with h9 | h9 <;>
      rcases mul_neg_iff.mp hside with hs | hs
    · exact mul_pos hs.1 h9.1
    · linarith [h9.2, hs.2]
    · linarith [h9.2, hs.2]
    · exact mul_pos_of_neg_of_neg hs.1 h9.1
  · nlinarith only [hside]

theorem crossing_determinant_coordinates (a b c d v : Space) (lam mu : ℝ)
    (heq : a + lam • (b-a) = c + mu • (d-c)) :
    det3 (b-a) (d-c) (a-c) = 0 ∧
    det3 (c-a) (d-c) v = lam * det3 (b-a) (d-c) v ∧
    -det3 (b-a) (c-a) v = mu * det3 (b-a) (d-c) v := by
  have hca : c-a = lam • (b-a) - mu • (d-c) := by
    calc
      c-a = (c + mu • (d-c)) - a - mu • (d-c) := by module
      _ = _ := by rw [← heq]; module
  have hac : a-c = -(c-a) := by module
  rw [hac, hca]
  simp [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply]
  constructor
  · ring
  · constructor <;> ring

/-- A proper planar crossing with opposite third-vertex signs satisfies all
eight inequalities which persist in an open neighborhood. -/
theorem crossing_core_at_planar_crossing (a b c d z q : Space) (lam mu : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (heq : a + lam • (b-a) = c + mu • (d-c))
    (hopposite : det3 (b-a) (d-c) (q-c) * det3 (b-a) (d-c) (z-a) < 0) :
    CrossingCore a b c d z q := by
  obtain ⟨hΔ, hNB, hMB⟩ := crossing_determinant_coordinates a b c d (q-c) lam mu heq
  obtain ⟨_, hNR, hMR⟩ := crossing_determinant_coordinates a b c d (z-a) lam mu heq
  have hDB : det3 (b-a) (d-c) (q-c) ≠ 0 := by
    intro h; simp [h] at hopposite
  have hDR : det3 (b-a) (d-c) (z-a) ≠ 0 := by
    intro h; simp [h] at hopposite
  have pos (D : ℝ) (hD : D ≠ 0) (t : ℝ) (ht : 0 < t) : 0 < (t*D)*D := by
    nlinarith [sq_pos_of_ne_zero hD, mul_pos ht (sq_pos_of_ne_zero hD)]
  have rest (D : ℝ) (hD : D ≠ 0) (t : ℝ) (ht : t < 1) : 0 < (D-t*D)*D := by
    nlinarith [pos D hD (1-t) (by linarith)]
  dsimp [CrossingCore]
  rw [hΔ, hNB, hMB, hNR, hMR]
  simpa only [sub_zero, add_zero] using
    And.intro (pos _ hDB lam hlam0) (And.intro (pos _ hDR mu hmu0)
      (And.intro (rest _ hDB lam hlam1) (And.intro (rest _ hDR mu hmu1)
        (And.intro (pos _ hDB mu hmu0) (And.intro (pos _ hDR lam hlam0)
          (And.intro (rest _ hDB mu hmu1) (And.intro (rest _ hDR lam hlam1) hopposite)))))))

/-- Lemma 5's open neighborhood and sign implication, with the two strict
mutual piercings as its exact checked conclusion. -/
theorem proper_crossing_neighborhood (p : Fin 6 → Space) (lam mu : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (heq : p 0 + lam • (p 1-p 0) = p 2 + mu • (p 3-p 2))
    (hopposite : det3 (p 1-p 0) (p 3-p 2) (p 5-p 2) *
      det3 (p 1-p 0) (p 3-p 2) (p 4-p 0) < 0) :
    ∃ U : Set (Fin 6 → Space), IsOpen U ∧ p ∈ U ∧
      ∀ p' ∈ U, det3 (p' 1-p' 0) (p' 3-p' 2) (p' 0-p' 2) *
        det3 (p' 1-p' 0) (p' 3-p' 2) (p' 4-p' 0) < 0 →
        ∃ x y : Space,
          inOpenBase (p' 0) (p' 1) x ∧ inPositiveTriangle (p' 2) (p' 3) (p' 5) x ∧
          inOpenBase (p' 2) (p' 3) y ∧ inPositiveTriangle (p' 0) (p' 1) (p' 4) y := by
  refine ⟨{p | CrossingCore (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)},
    crossing_core_open, crossing_core_at_planar_crossing _ _ _ _ _ _ lam mu
      hlam0 hlam1 hmu0 hmu1 heq hopposite, ?_⟩
  intro p' hp' hside
  exact crossing_certificate_piercings _ _ _ _ _ _ (crossing_core_certificate _ _ _ _ _ _ hp' hside)

end
end Trefoil.Hopf

/- Source module: HopfLineEscape -/
namespace Trefoil.Hopf
open Set Filter Metric Topology

theorem no_max_at_interior_of_injective {f : ℝ → ℝ} {a t b : ℝ}
    (hat : a < t) (htb : t < b) (hc : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) : ¬∀ s ∈ Icc a b, f s ≤ f t := by
  intro hm
  have hatb : a ≤ b := (hat.trans htb).le
  have ht : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  rcases hc.strictMonoOn_of_injOn_Icc' hatb hi with hmono | hanti
  · exact (not_lt_of_ge (hm b (right_mem_Icc.mpr hatb)))
      (hmono ht (right_mem_Icc.mpr hatb) htb)
  · exact (not_lt_of_ge (hm a (left_mem_Icc.mpr hatb)))
      (hanti (left_mem_Icc.mpr hatb) ht hat)

/-- The topological line-escape argument: if a set has a continuous injective
real coordinate, a ring cannot remain in that set locally at a coordinate
maximum. No differentiability or tameness is used. -/
theorem ContinuousRing.escape_at_coordinate_max (K : ContinuousRing)
    (L : Set Space) (h : Space → ℝ) (hc : Continuous h) (hinj : InjOn h L)
    {e : Space} (he : e ∈ K.carrier ∩ L)
    (hmax : ∀ x ∈ K.carrier ∩ L, h x ≤ h e) : e ∈ closure (K.carrier \ L) := by
  by_contra hout
  obtain ⟨s, hs⟩ := he.1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : SourceCircle) = s := by
    induction s using QuotientAddGroup.induction_on with
    | _ r => exact ⟨r, rfl⟩
  let γ : ℝ → Space := fun r => K.curve (r : SourceCircle)
  have hγ : Continuous γ := K.embedded.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have heq : γ t = e := (congrArg K.curve ht).trans hs
  have hevent : ∀ᶠ x in 𝓝 e, x ∉ closure (K.carrier \ L) :=
    isClosed_closure.isOpen_compl.mem_nhds hout
  have hpull : ∀ᶠ r in 𝓝 t, γ r ∉ closure (K.carrier \ L) :=
    (hγ.tendsto t).eventually (by simpa only [heq] using hevent)
  have hlocal : ∀ᶠ r in 𝓝 t, γ r ∈ L := hpull.mono (by
    intro r hr
    by_contra hnot
    exact hr (subset_closure ⟨⟨(r : SourceCircle), rfl⟩, hnot⟩))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let ε : ℝ := min (δ/2) (1/4)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεquarter : ε ≤ 1/4 := min_le_right _ _
  have inL (r : ℝ) (hr : r ∈ Icc (t-ε) (t+ε)) : γ r ∈ L := by
    apply hball
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have source_inj : InjOn γ (Icc (t-ε) (t+ε)) := by
    intro x hx y hy hxy
    have source : (x : SourceCircle) = (y : SourceCircle) := K.embedded.injective hxy
    have bounds (r : ℝ) (hr : r ∈ Icc (t-ε) (t+ε)) :
        r ∈ Ico (t-1/2) (t-1/2+1) := by
      constructor <;> linarith [hr.1, hr.2]
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (bounds x hx) (bounds y hy)).mp source
  have scalar_inj : InjOn (h ∘ γ) (Icc (t-ε) (t+ε)) := by
    intro x hx y hy hxy
    exact source_inj hx hy (hinj (inL x hx) (inL y hy) hxy)
  apply no_max_at_interior_of_injective (f := h ∘ γ) (a := t-ε) (t := t) (b := t+ε)
    (by linarith) (by linarith)
    (hc.comp hγ).continuousOn scalar_inj
  intro r hr
  change h (γ r) ≤ h (γ t)
  rw [heq]
  exact hmax _ ⟨⟨(r : SourceCircle), rfl⟩, inL r hr⟩

theorem ContinuousRing.escape_at_coordinate_min (K : ContinuousRing)
    (L : Set Space) (h : Space → ℝ) (hc : Continuous h) (hinj : InjOn h L)
    {e : Space} (he : e ∈ K.carrier ∩ L)
    (hmin : ∀ x ∈ K.carrier ∩ L, h e ≤ h x) : e ∈ closure (K.carrier \ L) := by
  apply K.escape_at_coordinate_max L (fun x => -h x) hc.neg
    (fun _ hx _ hy hxy => hinj hx hy (neg_injective hxy)) he
  intro x hx
  exact neg_le_neg (hmin x hx)

theorem ContinuousRing.not_subset_real_coordinate (K : ContinuousRing)
    (L : Set Space) (h : Space → ℝ) (hc : Continuous h) (hinj : InjOn h L) :
    ¬K.carrier ⊆ L := by
  intro hsub
  obtain ⟨e, he, hmax⟩ := K.compact.exists_isMaxOn K.nonempty hc.continuousOn
  have hout := K.escape_at_coordinate_max L h hc hinj ⟨he, hsub he⟩
    (fun x hx => hmax hx.1)
  have hempty : K.carrier \ L = ∅ := sdiff_eq_empty.mpr hsub
  simpa [hempty] using hout

def affineLine (p v : Space) : Set Space := range (fun t : ℝ => p + t • v)

theorem coordinate_injective_on_line (p v : Space) (i : Fin 3) (hi : v i ≠ 0) :
    InjOn (fun x : Space => x i) (affineLine p v) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ heq
  have hcoord : p i + s * v i = p i + t * v i := heq
  have hst : s = t := mul_right_cancel₀ hi (add_left_cancel hcoord)
  rw [hst]

theorem ContinuousRing.not_contained_in_line (K : ContinuousRing) (p v : Space) (hv : v ≠ 0) :
    ¬K.carrier ⊆ affineLine p v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hv
    ext i
    exact h i
  exact K.not_subset_real_coordinate (affineLine p v) (fun x => x i)
    (by fun_prop) (coordinate_injective_on_line p v i hi)

theorem mem_affineLine_iff (p v x : Space) (i : Fin 3) (hi : v i ≠ 0) :
    x ∈ affineLine p v ↔ x = p + ((x i-p i)/v i) • v := by
  constructor
  · rintro ⟨t, rfl⟩
    have h : ((p + t • v) i-p i)/v i = t := by
      change (p i + t * v i-p i)/v i = t
      field_simp
      <;> ring
    rw [h]
  · intro h
    exact ⟨(x i-p i)/v i, h.symm⟩

theorem isClosed_affineLine (p v : Space) (i : Fin 3) (hi : v i ≠ 0) :
    IsClosed (affineLine p v) := by
  have heq : affineLine p v = {x | x = p + ((x i-p i)/v i) • v} := by
    ext x
    exact mem_affineLine_iff p v x i hi
  rw [heq]
  apply isClosed_eq continuous_id
  fun_prop

theorem convex_affineLine (p v : Space) : Convex ℝ (affineLine p v) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b ha hb hab
  refine ⟨a*s+b*t, ?_⟩
  calc
    p + (a*s+b*t) • v = (a+b) • p + (a*s+b*t) • v := by rw [hab, one_smul]
    _ = a • (p+s • v) + b • (p+t • v) := by module

theorem mem_segment_of_line_coordinate_bounds (p v a b x : Space) (i : Fin 3) (hi : v i ≠ 0)
    (ha : a ∈ affineLine p v) (hb : b ∈ affineLine p v) (hx : x ∈ affineLine p v)
    (hax : a i ≤ x i) (hxb : x i ≤ b i) : x ∈ segment ℝ a b := by
  by_cases heq : a i = b i
  · have hxa : x = a := coordinate_injective_on_line p v i hi hx ha (by linarith)
    rw [hxa]
    exact left_mem_segment ℝ a b
  · have hab : a i < b i := lt_of_le_of_ne (hax.trans hxb) heq
    let t := (x i-a i)/(b i-a i)
    have hden : 0 < b i-a i := sub_pos.mpr hab
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hz : (1-t) • a + t • b ∈ affineLine p v :=
      convex_affineLine p v ha hb (by linarith) ht0 (by ring)
    have hcoord : ((1-t) • a + t • b) i = x i := by
      change (1-t)*a i + t*b i = x i
      dsimp [t]
      field_simp
      <;> ring
    have he : (1-t) • a + t • b = x := coordinate_injective_on_line p v i hi hz hx hcoord
    exact ⟨1-t, t, by linarith, ht0, by ring, he⟩

/-- Removing any affine line from a continuous ring leaves the same closed
convex hull. The extrema used in the argument are actual ring points. -/
theorem ContinuousRing.closure_convexHull_remove_line (K : ContinuousRing)
    (p v : Space) (hv : v ≠ 0) :
    closure (convexHull ℝ (K.carrier \ affineLine p v)) = closure (convexHull ℝ K.carrier) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hv
    ext i
    exact h i
  let L := affineLine p v
  let C := closure (convexHull ℝ (K.carrier \ L))
  have hconv : Convex ℝ C := (convex_convexHull ℝ (K.carrier \ L)).closure
  have hsub : K.carrier ⊆ C := by
    intro x hx
    by_cases hxl : x ∈ L
    · have hcompact : IsCompact (K.carrier ∩ L) :=
        K.compact.inter_right (isClosed_affineLine p v i hi)
      have hn : (K.carrier ∩ L).Nonempty := ⟨x, hx, hxl⟩
      have hc : Continuous (fun x : Space => x i) := by fun_prop
      obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hn hc.continuousOn
      obtain ⟨b, hb, hmax⟩ := hcompact.exists_isMaxOn hn hc.continuousOn
      have haC : a ∈ C := closure_mono (subset_convexHull ℝ (K.carrier \ L))
        (K.escape_at_coordinate_min L _ hc (coordinate_injective_on_line p v i hi) ha hmin)
      have hbC : b ∈ C := closure_mono (subset_convexHull ℝ (K.carrier \ L))
        (K.escape_at_coordinate_max L _ hc (coordinate_injective_on_line p v i hi) hb hmax)
      exact hconv.segment_subset haC hbC
        (mem_segment_of_line_coordinate_bounds p v a b x i hi ha.2 hb.2 hxl
          (hmin ⟨hx, hxl⟩) (hmax ⟨hx, hxl⟩))
    · exact subset_closure (subset_convexHull ℝ (K.carrier \ L) ⟨hx, hxl⟩)
  apply le_antisymm
  · exact closure_mono (convexHull_mono sdiff_subset)
  · exact closure_minimal (convexHull_min hsub hconv) isClosed_closure

end Trefoil.Hopf

/- Source module: HopfRelativeInterior -/
namespace Trefoil.Hopf
open Set Topology

theorem affineSpan_closure_space (s : Set Space) :
    affineSpan ℝ (closure s) = affineSpan ℝ s := by
  apply le_antisymm
  · exact affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ s)
      (affineSpan ℝ s).isClosed_of_finiteDimensional)
  · exact affineSpan_mono ℝ subset_closure

/-- Relative interior is unchanged by closing a convex set in finite dimension. -/
theorem intrinsicInterior_closure_space {s : Set Space} (hs : Convex ℝ s) :
    intrinsicInterior ℝ (closure s) = intrinsicInterior ℝ s := by
  by_cases hn : s.Nonempty
  · obtain ⟨p, hp⟩ := hn
    let A := affineSpan ℝ s
    let pA : A := ⟨p, subset_affineSpan ℝ s hp⟩
    letI : Nonempty A := ⟨pA⟩
    let e := (AffineIsometryEquiv.constVSub ℝ pA).symm
    let f := A.subtype.comp e.toAffineEquiv.toAffineMap
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
    have himage : f '' (f ⁻¹' s) = s := by
      apply image_preimage_eq_of_subset
      intro x hx
      refine ⟨e.symm ⟨x, subset_affineSpan ℝ s hx⟩, ?_⟩
      change (e (e.symm ⟨x, subset_affineSpan ℝ s hx⟩)).val = x
      simp
    have hclosure : closure (f ⁻¹' s) = f ⁻¹' closure s := by
      rw [hf.closure_eq_preimage_closure_image, himage]
    have hnonempty : (interior (f ⁻¹' s)).Nonempty := by
      obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hs ⟨p, hp⟩
      obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
      refine ⟨e.symm y, ?_⟩
      change e.symm y ∈ interior (e.toHomeomorph ⁻¹' (Subtype.val ⁻¹' s))
      rw [← e.toHomeomorph.preimage_interior]
      simpa using hy
    have hint : interior (f ⁻¹' closure s) = interior (f ⁻¹' s) := by
      rw [← hclosure]
      exact (hs.affine_preimage f).interior_closure_eq_interior_of_nonempty_interior hnonempty
    rw [intrinsicInterior, intrinsicInterior, affineSpan_closure_space]
    congr 1
    apply Set.preimage_injective.mpr e.surjective
    change e.toHomeomorph ⁻¹' interior (Subtype.val ⁻¹' closure s) =
      e.toHomeomorph ⁻¹' interior (Subtype.val ⁻¹' s)
    rw [e.toHomeomorph.preimage_interior, e.toHomeomorph.preimage_interior]
    exact hint
  · rw [not_nonempty_iff_eq_empty.mp hn, closure_empty]

theorem intrinsicInterior_eq_of_closure_eq {s t : Set Space}
    (hs : Convex ℝ s) (ht : Convex ℝ t) (h : closure s = closure t) :
    intrinsicInterior ℝ s = intrinsicInterior ℝ t := by
  rw [← intrinsicInterior_closure_space hs, ← intrinsicInterior_closure_space ht, h]

/-- The manuscript's off-line relative-interior preservation statement. -/
theorem ContinuousRing.intrinsicInterior_convexHull_remove_line (K : ContinuousRing)
    (p v : Space) (hv : v ≠ 0) :
    intrinsicInterior ℝ (convexHull ℝ (K.carrier \ affineLine p v)) =
      intrinsicInterior ℝ (convexHull ℝ K.carrier) := by
  exact intrinsicInterior_eq_of_closure_eq (convex_convexHull ℝ _)
    (convex_convexHull ℝ _) (K.closure_convexHull_remove_line p v hv)

end Trefoil.Hopf

/- Source module: HopfAnchoredSupport -/
namespace Trefoil.Hopf
open Set Filter Topology

theorem exists_beyond_intrinsicInterior {s : Set Space} {a b : Space}
    (ha : a ∈ intrinsicInterior ℝ s) (hb : b ∈ affineSpan ℝ s) :
    ∃ t : ℝ, 1 < t ∧ b + t • (a-b) ∈ s := by
  obtain ⟨aA, haA, rfl⟩ := mem_intrinsicInterior.mp ha
  let bA : affineSpan ℝ s := ⟨b, hb⟩
  letI : Nonempty (affineSpan ℝ s) := ⟨aA⟩
  have hlim : Tendsto (AffineMap.lineMap bA aA : ℝ → affineSpan ℝ s) (𝓝 1) (𝓝 aA) := by
    simpa using (AffineMap.lineMap_continuous (p := bA) (q := aA)).tendsto (1 : ℝ)
  obtain ⟨t, ht, hmem⟩ := (hlim.eventually_mem (mem_interior_iff_mem_nhds.mp haA)).exists_gt
  refine ⟨t, ht, ?_⟩
  have heq : ((AffineMap.lineMap bA aA t : affineSpan ℝ s) : Space) =
      b + t • ((aA : Space)-b) := by
    simp [AffineMap.lineMap_apply, bA, add_comm]
  exact heq ▸ hmem

/-- A finite positive convex support containing a prescribed anchor. The other
vertices avoid the anchor-to-interior-point line. This statement does not yet
assert affine independence after adjoining the anchor. -/
theorem ContinuousRing.anchored_positive_support (K : ContinuousRing) {a b : Space}
    (hb : b ∈ K.carrier) (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ K.carrier))
    (hab : a ≠ b) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Space) (w : ι → ℝ) (c : ℝ),
      (∀ i, q i ∈ K.carrier \ affineLine b (a-b)) ∧
      AffineIndependent ℝ q ∧ (∀ i, 0 < w i) ∧ 0 < c ∧
      c + ∑ i, w i = 1 ∧ c • b + ∑ i, w i • q i = a := by
  have hv : a-b ≠ 0 := sub_ne_zero.mpr hab
  let S := convexHull ℝ (K.carrier \ affineLine b (a-b))
  have hrel : a ∈ intrinsicInterior ℝ S := by
    rw [K.intrinsicInterior_convexHull_remove_line b (a-b) hv]
    exact ha
  have hspan : affineSpan ℝ S = affineSpan ℝ (convexHull ℝ K.carrier) := by
    rw [← affineSpan_closure_space S, K.closure_convexHull_remove_line b (a-b) hv,
      affineSpan_closure_space]
  have hbspan : b ∈ affineSpan ℝ S := by
    rw [hspan]
    exact subset_affineSpan ℝ _ (subset_convexHull ℝ _ hb)
  obtain ⟨t, ht, hts⟩ := exists_beyond_intrinsicInterior hrel hbspan
  obtain ⟨ι, hι, q, α, hq, hqi, hα, hsum, hpoint⟩ :=
    eq_pos_convex_span_of_mem_convexHull hts
  letI := hι
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hti : t ≠ 0 := ht0.ne'
  have hinv : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  refine ⟨ι, hι, q, fun i => t⁻¹ * α i, 1-t⁻¹,
    (fun i => hq (mem_range_self i)), hqi,
    (fun i => mul_pos (inv_pos.mpr ht0) (hα i)), sub_pos.mpr hinv, ?_, ?_⟩
  · rw [← Finset.mul_sum, hsum]
    ring
  · simp_rw [mul_smul]
    rw [← Finset.smul_sum, hpoint]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hti, one_smul]
    module

end Trefoil.Hopf

/- Source module: HopfAffineSection -/
namespace Trefoil.Hopf
open Set Finset

theorem affine_apply_weighted_sum {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (q : ι → Space) (f : Space →ᵃ[ℝ] ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    f (∑ i ∈ s, w i • q i) = ∑ i ∈ s, w i * f (q i) := by
  have hf (x : Space) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  rw [hf (∑ i ∈ s, w i • q i)]
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    (∑ i ∈ s, w i * f.linear (q i)) + f 0 =
        ∑ i ∈ s, w i * (f.linear (q i) + f 0) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul]
    _ = _ := sum_congr rfl (fun i hi => by rw [← hf])

/-- Geometric finite-section lemma: the output is an actual point of the
source chord, on the zero-height plane and strictly on the positive side of
the second affine coordinate. -/
theorem finite_affine_section (S R : Finset Space) (hSR : S ⊆ R)
    (weight : Space → ℝ) (p c : Space) (height value : Space →ᵃ[ℝ] ℝ)
    (hw : ∀ x ∈ S, 0 < weight x) (hsum : ∑ x ∈ S, weight x = 1)
    (hpoint : ∑ x ∈ S, weight x • x = p)
    (hpheight : height p = 0) (hpvalue : value p = 0)
    (hc : c ∈ convexHull ℝ (S : Set Space)) (hcheight : height c = 0)
    (hcvalue : value c < 0) (hpositive : ∃ x ∈ R, 0 < height x) :
    ∃ u ∈ R, ∃ v ∈ S, ∃ w : Space,
      0 < height u ∧ height v ≤ 0 ∧
      (∀ x ∈ R, 0 < height x → value x / height x ≤ value u / height u) ∧
      w ∈ segment ℝ u v ∧ height w = 0 ∧ 0 < value w ∧
      w = (height u - height v)⁻¹ • (height u • v - height v • u) ∧
      (height v = 0 → w = v) := by
  classical
  obtain ⟨witness, hwitness, hwitness_sum, hwitness_point⟩ := Finset.mem_convexHull.mp hc
  rw [S.centerMass_eq_of_sum_1 id hwitness_sum] at hwitness_point
  simp only [id_eq] at hwitness_point
  have hwh : ∑ x ∈ S, weight x * height x = 0 := by
    rw [← affine_apply_weighted_sum S weight (fun x => x) height hsum, hpoint, hpheight]
  have hwv : ∑ x ∈ S, weight x * value x = 0 := by
    rw [← affine_apply_weighted_sum S weight (fun x => x) value hsum, hpoint, hpvalue]
  have hqh : ∑ x ∈ S, witness x * height x = 0 := by
    rw [← affine_apply_weighted_sum S witness (fun x => x) height hwitness_sum,
      hwitness_point, hcheight]
  have hqv : ∑ x ∈ S, witness x * value x < 0 := by
    rw [← affine_apply_weighted_sum S witness (fun x => x) value hwitness_sum, hwitness_point]
    exact hcvalue
  obtain ⟨u, hu, v, hv, hup, hvn, hmax, hcut⟩ :=
    finite_section_coordinates S R hSR weight witness height value
      hw hwitness hwh hwv hqh hqv hpositive
  let d := height u - height v
  have hd : 0 < d := sub_pos.mpr (lt_of_le_of_lt hvn hup)
  let a := -height v / d
  let b := height u / d
  have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hvn) hd.le
  have hb : 0 ≤ b := (div_pos hup hd).le
  have hab : a+b = 1 := by
    change -height v / d + height u / d = 1
    rw [← add_div]
    have hnum : -height v + height u = d := by dsimp [d]; ring
    rw [hnum, div_self hd.ne']
  let w := a • u + b • v
  have heval (f : Space →ᵃ[ℝ] ℝ) : f w = a * f u + b * f v := by
    have hf (x : Space) : f x = f.linear x + f 0 := by
      simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
    rw [hf w, hf u, hf v]
    simp only [w, map_add, map_smul, smul_eq_mul]
    nlinarith only [congrArg (fun t : ℝ => t * f 0) hab]
  have hwheight : height w = 0 := by
    rw [heval]
    dsimp [a, b]
    ring
  have hwvalue : 0 < value w := by
    rw [heval]
    convert hcut using 1 <;> dsimp [a, b, d] <;> ring
  refine ⟨u, hu, v, hv, w, hup, hvn, hmax,
    ⟨a, b, ha, hb, hab, rfl⟩, hwheight, hwvalue, ?_, ?_⟩
  · dsimp [w, a, b, d]
    simp only [smul_sub, smul_smul, div_eq_mul_inv, neg_smul]
    module
  · intro hz
    dsimp [w, a, b, d]
    simp [hz, hup.ne']

end Trefoil.Hopf

/- Source module: HopfPositiveInterior -/
namespace Trefoil.Hopf
open Set Finset

/-- Every strictly positive finite convex combination lies in the relative
interior of the convex hull of the displayed points. No independence is needed. -/
theorem positive_sum_mem_intrinsicInterior {ι : Type*} [Fintype ι]
    (q : ι → Space) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, w i • q i) ∈ intrinsicInterior ℝ (convexHull ℝ (range q)) := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    simp at hw1
  letI := hne
  have hcn : (convexHull ℝ (range q)).Nonempty :=
    ⟨q (Classical.choice hne), subset_convexHull ℝ _ (mem_range_self _)⟩
  have hcv := convex_convexHull ℝ (range q)
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior hcv hcn
  have hyc := intrinsicInterior_subset hy
  rw [convexHull_range_eq_exists_affineCombination] at hyc
  obtain ⟨s, θ₀, hθ₀, hθ₀sum, hθ₀point⟩ := hyc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hθ₀sum] at hθ₀point
  let θ : ι → ℝ := fun i => if i ∈ s then θ₀ i else 0
  have hθ : ∀ i, 0 ≤ θ i := by intro i; dsimp [θ]; split_ifs with h; exact hθ₀ i h; rfl
  have hθsum : ∑ i, θ i = 1 := by simpa [θ] using hθ₀sum
  have hθpoint : ∑ i, θ i • q i = y := by simpa [θ, ite_smul] using hθ₀point
  have hθpos : ∃ i, 0 < θ i := by
    by_contra! h
    have hn := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  obtain ⟨τ, k, hτ, hnn, _, _, _, _⟩ := positive_coordinate_pivot w θ hw hθpos
  let ε := min (τ/2) (1/2 : ℝ)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hετ : ε ≤ τ := (min_le_left _ _).trans (by linarith)
  have hrest : ∀ i, 0 ≤ w i-ε*θ i := by
    intro i
    nlinarith [hnn i, hθ i]
  let v : ι → ℝ := fun i => (1-ε)⁻¹ * (w i-ε*θ i)
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (inv_nonneg.mpr (by linarith)) (hrest i)
  have hv1 : ∑ i, v i = 1 := by
    dsimp [v]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, hw1, hθsum, mul_one,
      inv_mul_cancel₀ (sub_pos.mpr hε1).ne']
  let z := ∑ i, v i • q i
  have hz : z ∈ convexHull ℝ (range q) :=
    mem_convexHull_of_exists_fintype v q hv hv1 (fun i => mem_range_self i) rfl
  have hcombo : ε • y + (1-ε) • z = ∑ i, w i • q i := by
    dsimp [z, v]
    simp_rw [mul_smul]
    rw [← smul_sum, smul_smul, mul_inv_cancel₀ (sub_pos.mpr hε1).ne', one_smul]
    simp_rw [sub_smul, mul_smul]
    rw [sum_sub_distrib, ← smul_sum, hθpoint]
    abel
  apply hcv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
    (by rw [intrinsicClosure_eq_closure]; exact subset_closure hz)
  exact ⟨ε, 1-ε, hε, sub_pos.mpr hε1, by ring, hcombo⟩

end Trefoil.Hopf

/- Source module: HopfSimplexExtraction -/
namespace Trefoil.Hopf
open Set Finset

theorem sum_smul_sub {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι → Space) (b : Space) :
    ∑ i, w i • (q i-b) = (∑ i, w i • q i) - (∑ i, w i) • b := by
  simp only [smul_sub, sum_sub_distrib, sum_smul]

theorem affine_relation_of_dependent_differences {ι : Type*} [Fintype ι]
    (q : ι → Space) (b : Space) (hq : AffineIndependent ℝ q)
    (hdep : ¬LinearIndependent ℝ (fun i => q i-b)) :
    ∃ β : ι → ℝ, (∑ i, β i = 1) ∧ (∑ i, β i • q i = b) := by
  obtain ⟨d, hd, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hs : (∑ i, d i) ≠ 0 := by
    intro hs
    have hv : ∑ i, d i • q i = 0 := by
      rw [sum_smul_sub, hs, zero_smul, sub_zero] at hd
      exact hd
    exact hj (hq.eq_zero_of_sum_eq_zero hs hv j (mem_univ _))
  refine ⟨fun i => (∑ j, d j)⁻¹ * d i, ?_, ?_⟩
  · rw [← mul_sum, inv_mul_cancel₀ hs]
  · simp_rw [mul_smul]
    rw [← smul_sum]
    rw [sum_smul_sub, sub_eq_zero] at hd
    rw [hd, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem independent_after_pivot {ι : Type*} [Fintype ι]
    (q : ι → Space) (b : Space) (hq : AffineIndependent ℝ q)
    (β : ι → ℝ) (hβsum : ∑ i, β i = 1) (hβpoint : ∑ i, β i • q i = b)
    (k : ι) (hk : β k ≠ 0) (P : ι → Prop) [DecidablePred P] (hPk : ¬P k) :
    LinearIndependent ℝ (fun i : {i // P i} => q i-b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let f : ι → ℝ := fun j => if h : P j then g ⟨j,h⟩ else 0
  have hsum (u : ι → Space) : ∑ j, f j • u j = ∑ j : {j // P j}, g j • u j := by
    calc
      _ = ∑ j ∈ univ.filter P, f j • u j := by
        symm
        apply sum_subset (filter_subset _ _)
        intro j hj hnot
        have hn : ¬P j := by simpa using hnot
        simp [f, hn]
      _ = ∑ j : {j // P j}, f j • u j := Finset.sum_subtype _ (by simp) _
      _ = _ := sum_congr rfl (fun j _ => by simp [f, j.property])
  have hzero : ∑ j, f j • (q j-b) = 0 := (hsum _).trans hg
  rw [sum_smul_sub, sub_eq_zero] at hzero
  let s := ∑ j, f j
  have hrel_sum : ∑ j, (f j-s*β j) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hβsum, mul_one]
    exact sub_self _
  have hrel_point : ∑ j, (f j-s*β j) • q j = 0 := by
    simp_rw [sub_smul, mul_smul]
    rw [sum_sub_distrib, ← smul_sum, hβpoint, hzero, sub_self]
  have hall := hq.eq_zero_of_sum_eq_zero hrel_sum hrel_point
  have hs : s = 0 := by
    have h := hall k (mem_univ _)
    simp only [f, dif_neg hPk, zero_sub, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hk
  have h := hall i (mem_univ _)
  simpa [hs, f, i.property] using h

/-- The anchor-preserving elimination step. The output differences are
linearly independent, so adjoining the anchor gives an independent simplex. -/
theorem anchored_independent_reduction {ι : Type} [Fintype ι]
    (q : ι → Space) (w : ι → ℝ) (a b : Space) (c : ℝ)
    (hq : AffineIndependent ℝ q) (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hsum : c + ∑ i, w i = 1) (hpoint : c • b + ∑ i, w i • q i = a) :
    ∃ (J : Type) (_ : Fintype J) (e : J → ι) (v : J → ℝ) (d : ℝ),
      Function.Injective e ∧ LinearIndependent ℝ (fun j => q (e j)-b) ∧
      (∀ j, 0 < v j) ∧ 0 < d ∧ d + ∑ j, v j = 1 ∧
      d • b + ∑ j, v j • q (e j) = a := by
  classical
  by_cases hind : LinearIndependent ℝ (fun i => q i-b)
  · exact ⟨ι, inferInstance, id, w, c, Function.injective_id, hind, hw, hc, hsum, hpoint⟩
  obtain ⟨β, hβsum, hβpoint⟩ := affine_relation_of_dependent_differences q b hq hind
  have hβpos : ∃ i, 0 < β i := by
    by_contra! h
    have hn := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  obtain ⟨τ, k, hτ, hn, hk, hz, _, _⟩ := positive_coordinate_pivot w β hw hβpos
  let P : ι → Prop := fun i => 0 < w i-τ*β i
  let J := {i // P i}
  let v : J → ℝ := fun i => w i-τ*β i
  have hPk : ¬P k := by dsimp [P]; rw [hz]; exact lt_irrefl _
  have hlin := independent_after_pivot q b hq β hβsum hβpoint k hk.ne' P hPk
  have hweight : ∑ j : J, v j = ∑ i, (w i-τ*β i) := by
    change (∑ j : {i // P i}, (w j-τ*β j)) = _
    rw [← Finset.sum_subtype (univ.filter P) (by simp) (fun i => w i-τ*β i)]
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    have h : ¬P i := by simpa using hnot
    exact le_antisymm (le_of_not_gt h) (hn i)
  have hvector : ∑ j : J, v j • q j = ∑ i, (w i-τ*β i) • q i := by
    change (∑ j : {i // P i}, (w j-τ*β j) • q j) = _
    rw [← Finset.sum_subtype (univ.filter P) (by simp) (fun i => (w i-τ*β i) • q i)]
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    have h : ¬P i := by simpa using hnot
    rw [le_antisymm (le_of_not_gt h) (hn i), zero_smul]
  refine ⟨J, inferInstance, Subtype.val, v, c+τ, Subtype.val_injective,
    hlin, (fun j => j.property), add_pos hc hτ, ?_, ?_⟩
  · rw [hweight, sum_sub_distrib, ← mul_sum, hβsum, mul_one]
    linarith
  · rw [hvector]
    simp_rw [sub_smul, mul_smul]
    rw [sum_sub_distrib, ← smul_sum, hβpoint]
    calc
      (c+τ) • b + ((∑ i, w i • q i) - τ • b) = c • b + ∑ i, w i • q i := by module
      _ = a := hpoint

theorem affineIndependent_with_anchor {ι : Type*} [Fintype ι]
    (q : ι → Space) (b : Space) (hq : LinearIndependent ℝ (fun i => q i-b)) :
    AffineIndependent ℝ (fun i : Option ι => i.elim b q) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hw hv
  have hd : ∑ i, w (some i) • (q i-b) = 0 := by
    rw [sum_smul_sub]
    have hs : ∑ i, w (some i) = -w none := by linarith
    rw [hs, neg_smul]
    simpa only [sub_neg_eq_add, add_comm] using hv
  have hz := Fintype.linearIndependent_iff.mp hq _ hd
  intro i
  cases i with
  | none => simpa [hz] using hw
  | some j => exact hz j

theorem support_card_at_least_two {ι : Type*} [Fintype ι]
    (q : ι → Space) (w : ι → ℝ) (a b : Space) (c : ℝ)
    (hab : a ≠ b) (hoff : ∀ i, q i ∉ affineLine b (a-b))
    (hw : ∀ i, 0 < w i) (hsum : c + ∑ i, w i = 1)
    (hpoint : c • b + ∑ i, w i • q i = a) : 2 ≤ Fintype.card ι := by
  classical
  by_contra hn
  have hcard : Fintype.card ι ≤ 1 := by omega
  letI : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  cases isEmpty_or_nonempty ι with
  | inl he =>
    letI := he
    simp only [sum_of_isEmpty, add_zero] at hsum hpoint
    rw [hsum, one_smul] at hpoint
    exact hab hpoint.symm
  | inr he =>
    letI := he
    let j : ι := Classical.choice he
    letI : Unique ι := ⟨⟨j⟩, fun i => Subsingleton.elim i j⟩
    have hj : (default : ι) = j := Subsingleton.elim _ _
    have hs : c + w j = 1 := by simpa only [Fintype.sum_unique, hj] using hsum
    have hp : c • b + w j • q j = a := by simpa only [Fintype.sum_unique, hj] using hpoint
    have hid : a-b = w j • (q j-b) := by
      rw [← hp, show c = 1-w j by linarith]
      module
    apply hoff j
    refine ⟨(w j)⁻¹, ?_⟩
    change b + (w j)⁻¹ • (a-b) = q j
    rw [hid, smul_smul, inv_mul_cancel₀ (hw j).ne', one_smul]
    abel

/-- An independent inscribed simplex containing the chosen point with all
barycentric coefficients positive. There are exactly two or three non-anchor
vertices; all avoid the line through the anchor and the interior point. -/
theorem ContinuousRing.anchored_simplex_support (K : ContinuousRing) {a b : Space}
    (hb : b ∈ K.carrier) (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ K.carrier))
    (hab : a ≠ b) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Space) (w : ι → ℝ) (c : ℝ),
      (Fintype.card ι = 2 ∨ Fintype.card ι = 3) ∧
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ K.carrier) ∧
      (∀ i, q i ∈ K.carrier \ affineLine b (a-b)) ∧
      AffineIndependent ℝ (fun i : Option ι => i.elim b q) ∧
      (∀ i, 0 < w i) ∧ 0 < c ∧ c + ∑ i, w i = 1 ∧
      c • b + ∑ i, w i • q i = a := by
  obtain ⟨I, hI, q, w, c, hq, hqi, hw, hc, hs, hp⟩ := K.anchored_positive_support hb ha hab
  letI := hI
  obtain ⟨J, hJ, e, v, d, he, hlin, hv, hd, hsum, hpoint⟩ :=
    anchored_independent_reduction q w a b c hqi hw hc hs hp
  letI := hJ
  have hmin : 2 ≤ Fintype.card J := support_card_at_least_two (q ∘ e) v a b d hab
    (fun j => (hq (e j)).2) hv hsum hpoint
  have hmax : Fintype.card J ≤ 3 := by
    simpa using hlin.fintype_card_le_finrank
  have hvec (j : J) : q (e j)-b ∈ vectorSpan ℝ K.carrier :=
    vsub_mem_vectorSpan ℝ (hq (e j)).1 hb
  have hspan : LinearIndependent ℝ (fun j => (⟨q (e j)-b, hvec j⟩ : vectorSpan ℝ K.carrier)) :=
    LinearIndependent.of_comp (vectorSpan ℝ K.carrier).subtype hlin
  exact ⟨J, hJ, q ∘ e, v, d, (by omega), hspan.fintype_card_le_finrank,
    (fun j => hq (e j)), affineIndependent_with_anchor (q ∘ e) b hlin,
    hv, hd, hsum, hpoint⟩

/-- Triangle-or-tetrahedron extraction in dimension three, with the anchor
at vertex zero and genuine intrinsic-interior membership. -/
theorem ContinuousRing.anchored_triangle_or_tetrahedron (K : ContinuousRing) {a b : Space}
    (hb : b ∈ K.carrier) (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ K.carrier))
    (hab : a ≠ b) :
    ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ n ≤ Module.finrank ℝ (vectorSpan ℝ K.carrier) ∧
      ∃ v : Fin (n+1) → Space, v 0 = b ∧ (∀ i, v i ∈ K.carrier) ∧
        (∀ i, i ≠ 0 → v i ∉ affineLine b (a-b)) ∧ AffineIndependent ℝ v ∧
        a ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) := by
  classical
  obtain ⟨I, hI, q, w, c, hcard, hdim, hq, hqi, hw, hc, hs, hp⟩ :=
    K.anchored_simplex_support hb ha hab
  letI := hI
  let e : Fin (Fintype.card I+1) ≃ Option I :=
    (finSuccEquiv' 0).trans (Equiv.optionCongr (Fintype.equivFin I).symm)
  let p : Option I → Space := fun i => i.elim b q
  let α : Option I → ℝ := fun i => i.elim c w
  have he0 : e 0 = none := by simp [e]
  have hpos : ∀ i, 0 < α i := by intro i; cases i <;> simp [α, hc, hw]
  have hsum : ∑ i, α i = 1 := by simpa [α, Fintype.sum_option] using hs
  have hpoint : ∑ i, α i • p i = a := by simpa [α, p, Fintype.sum_option] using hp
  have hinterior : a ∈ intrinsicInterior ℝ (convexHull ℝ (range p)) := by
    rw [← hpoint]
    exact positive_sum_mem_intrinsicInterior p α hpos hsum
  refine ⟨Fintype.card I, hcard, hdim, p ∘ e, ?_, ?_, ?_,
    hqi.comp_embedding e.toEmbedding, ?_⟩
  · simp [Function.comp_def, he0, p]
  · intro i
    change p (e i) ∈ K.carrier
    cases h : e i with
    | none => exact hb
    | some j => exact (hq j).1
  · intro i hi
    have hne : e i ≠ none := by rw [← he0]; exact fun h => hi (e.injective h)
    cases h : e i with
    | none => exact False.elim (hne h)
    | some j => simpa [Function.comp_def, h, p] using (hq j).2
  · rwa [e.surjective.range_comp]

/-- For a planar ring the tetrahedron alternative is impossible. The affine
dimension hypothesis allows the containing plane to be in any position. -/
theorem ContinuousRing.anchored_triangle (K : ContinuousRing) {a b : Space}
    (hb : b ∈ K.carrier) (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ K.carrier))
    (hab : a ≠ b) (hplanar : Module.finrank ℝ (vectorSpan ℝ K.carrier) ≤ 2) :
    ∃ v : Fin 3 → Space, v 0 = b ∧ (∀ i, v i ∈ K.carrier) ∧
      (∀ i, i ≠ 0 → v i ∉ affineLine b (a-b)) ∧ AffineIndependent ℝ v ∧
      a ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) := by
  obtain ⟨n, hn, hdim, v, hv⟩ := K.anchored_triangle_or_tetrahedron hb ha hab
  have hn2 : n = 2 := by omega
  subst n
  exact ⟨v, hv⟩

end Trefoil.Hopf

/- Source module: HopfBarycentricCoordinates -/
namespace Trefoil.Hopf
open Set Finset Topology Filter

structure BarycentricChart {ι : Type*} [Fintype ι] (q : ι → Space) where
  coord : Space →ᵃ[ℝ] (ι → ℝ)
  weighted : ∀ w : ι → ℝ, ∑ i, w i = 1 → coord (∑ i, w i • q i) = w
  reconstruct : ∀ x ∈ affineSpan ℝ (range q),
    (∑ i, coord x i = 1) ∧ (∑ i, coord x i • q i = x)

theorem barycentricChart_exists {ι : Type*} [Fintype ι]
    (q : ι → Space) (hq : AffineIndependent ℝ q) : Nonempty (BarycentricChart q) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (Space × ℝ) :=
    { toFun := fun w => (∑ i, w i • q i, ∑ i, w i)
      map_add' := by intros u v; simp [add_smul, sum_add_distrib]
      map_smul' := by intros r w; simp [smul_smul, smul_sum, mul_sum] }
  have hL : Function.Injective L := by
    intro u v h
    have hs : ∑ i, u i = ∑ i, v i := congrArg Prod.snd h
    have hp : ∑ i, u i • q i = ∑ i, v i • q i := congrArg Prod.fst h
    exact funext (fun i => hq.eq_of_sum_eq_sum hs hp i (mem_univ _))
  obtain ⟨G, hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  let C : Space →ᵃ[ℝ] (ι → ℝ) :=
    { toFun := fun x => G (x,1)
      linear := G.comp (LinearMap.inl ℝ Space ℝ)
      map_vadd' := by
        intro p v
        change G (v+p,1) = G (v,0) + G (p,1)
        rw [← map_add]
        simp }
  have hweighted (w : ι → ℝ) (hw : ∑ i, w i = 1) : C (∑ i, w i • q i) = w := by
    have heq : L w = (∑ i, w i • q i, 1) := Prod.ext rfl hw
    change G (∑ i, w i • q i, 1) = w
    rw [← heq]
    exact congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) => f w) hG
  refine ⟨⟨C, hweighted, ?_⟩⟩
  intro x hx
  obtain ⟨s, w, hs, hp⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ Space).mp hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hp
  let θ : ι → ℝ := fun i => if i ∈ s then w i else 0
  have hsum : ∑ i, θ i = 1 := by simpa [θ] using hs
  have hpoint : ∑ i, θ i • q i = x := by simpa [θ, ite_smul] using hp.symm
  have hcoord : C x = θ := by rw [← hpoint]; exact hweighted θ hsum
  rw [hcoord]
  exact ⟨hsum, hpoint⟩

theorem BarycentricChart.continuous {ι : Type*} [Fintype ι]
    {q : ι → Space} (C : BarycentricChart q) : Continuous C.coord :=
  C.coord.continuous_of_finiteDimensional

theorem BarycentricChart.vertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Space} (C : BarycentricChart q) (i : ι) : C.coord (q i) = Pi.single i 1 := by
  simpa using C.weighted (Pi.single i 1) (by simp)

theorem BarycentricChart.nonneg_of_mem_convexHull {ι : Type*} [Fintype ι]
    {q : ι → Space} (C : BarycentricChart q) {x : Space}
    (hx : x ∈ convexHull ℝ (range q)) : ∀ i, 0 ≤ C.coord x i := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw, hs, hp⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hp
  let θ : ι → ℝ := fun i => if i ∈ s then w i else 0
  have hsum : ∑ i, θ i = 1 := by simpa [θ] using hs
  have hpoint : ∑ i, θ i • q i = x := by simpa [θ, ite_smul] using hp
  rw [← hpoint, C.weighted θ hsum]
  intro i
  dsimp [θ]
  split_ifs with h
  · exact hw i h
  · rfl

/-- Strict barycentric coordinates characterize relative interior. -/
theorem BarycentricChart.positive_iff_intrinsicInterior {ι : Type*} [Fintype ι]
    {q : ι → Space} (C : BarycentricChart q) {x : Space}
    (hx : x ∈ affineSpan ℝ (range q)) :
    (∀ i, 0 < C.coord x i) ↔ x ∈ intrinsicInterior ℝ (convexHull ℝ (range q)) := by
  classical
  constructor
  · intro hpos
    obtain ⟨hs, hp⟩ := C.reconstruct x hx
    rw [← hp]
    exact positive_sum_mem_intrinsicInterior q (C.coord x) hpos hs
  · intro hri i
    have hnonneg := C.nonneg_of_mem_convexHull (intrinsicInterior_subset hri) i
    by_contra! hn
    have hz : C.coord x i = 0 := le_antisymm hn hnonneg
    have hqi : q i ∈ affineSpan ℝ (convexHull ℝ (range q)) :=
      subset_affineSpan ℝ _ (subset_convexHull ℝ _ (mem_range_self i))
    obtain ⟨t, ht, hmem⟩ := exists_beyond_intrinsicInterior hri hqi
    have hbad := C.nonneg_of_mem_convexHull hmem i
    have he : C.coord (q i + t • (x-q i)) = (1-t) • C.coord (q i) + t • C.coord x := by
      have h := C.coord.apply_lineMap (q i) x t
      rw [AffineMap.lineMap_apply_module' (q i) x t, AffineMap.lineMap_apply_module] at h
      simpa only [add_comm] using h
    rw [he, C.vertex] at hbad
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hz, mul_one,
      mul_zero, add_zero] at hbad
    linarith

theorem BarycentricChart.independent {ι : Type*} [Fintype ι]
    {q : ι → Space} (C : BarycentricChart q) : AffineIndependent ℝ q := by
  classical
  apply AffineIndependent.of_comp C.coord
  have heq : C.coord ∘ q = fun i => Pi.single i (1 : ℝ) := funext C.vertex
  rw [heq]
  convert! (Pi.basisFun ℝ ι).linearIndependent.affineIndependent using 1

theorem barycentricChart_of_vertices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → Space) (C : Space →ᵃ[ℝ] (ι → ℝ))
    (hv : ∀ i, C (q i) = Pi.single i 1) :
    ∃ B : BarycentricChart q, B.coord = C := by
  have hweighted (w : ι → ℝ) (hw : ∑ i, w i = 1) : C (∑ i, w i • q i) = w := by
    have h := Finset.map_affineCombination univ q w hw C
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
    rw [h]
    ext j
    simp [Function.comp_def, hv, Pi.single_apply, Finset.sum_apply]
  refine ⟨⟨C, hweighted, ?_⟩, rfl⟩
  intro x hx
  obtain ⟨s, w, hs, hp⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ Space).mp hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hp
  let θ : ι → ℝ := fun i => if i ∈ s then w i else 0
  have hsum : ∑ i, θ i = 1 := by simpa [θ] using hs
  have hpoint : ∑ i, θ i • q i = x := by simpa [θ, ite_smul] using hp.symm
  have hcoord : C x = θ := by rw [← hpoint]; exact hweighted θ hsum
  rw [hcoord]
  exact ⟨hsum, hpoint⟩

end Trefoil.Hopf

/- Source module: HopfVertexPerturbation -/
namespace Trefoil.Hopf
open Set Finset Filter Topology
noncomputable section

def replacementMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (r : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun w := w - (w k / r k) • r + Pi.single k (w k / r k)
  map_add' := by intros u v; ext i; by_cases hi : i=k <;> simp [Pi.single_apply, hi] <;> ring
  map_smul' := by intros t w; ext i; by_cases hi : i=k <;> simp [Pi.single_apply, hi] <;> ring

theorem replacementMap_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (r : ι → ℝ) (hr : r k ≠ 0) : replacementMap k r r = Pi.single k 1 := by
  simp [replacementMap, div_self hr]

theorem replacementMap_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k j : ι) (r : ι → ℝ) (hjk : j ≠ k) :
    replacementMap k r (Pi.single j 1) = Pi.single j 1 := by
  simp [replacementMap, Pi.single_apply, hjk.symm]

theorem replacementMap_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (w : ι → ℝ) : replacementMap k (Pi.single k 1) w = w := by
  ext i
  by_cases hi : i=k <;> simp [replacementMap, Pi.single_apply, hi]

theorem replacementMap_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (r w : ι → ℝ) (hr : r k ≠ 0) :
    replacementMap k r w k = w k / r k := by
  simp [replacementMap, div_mul_cancel₀ _ hr]

theorem replacementMap_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (r w : ι → ℝ) (hr : ∑ i, r i = 1) (hw : ∑ i, w i = 1) :
    ∑ i, replacementMap k r w i = 1 := by
  simp only [replacementMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr, hw, mul_one]
  simp

theorem sum_smul_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → Space) (w : ι → ℝ) (k : ι) (r : Space) :
    ∑ i, w i • Function.update q k r i = (∑ i, w i • q i) + w k • (r-q k) := by
  have heq (i : ι) : w i • Function.update q k r i =
      w i • q i + if i=k then w k • (r-q k) else 0 := by
    by_cases hi : i=k
    · subst i; simp; module
    · simp [Function.update_of_ne hi, hi]
  simp_rw [heq]
  rw [sum_add_distrib]
  simp

theorem replacementMap_reconstruct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Space} (C : BarycentricChart q) (k : ι) {r x : Space}
    (hr : r ∈ affineSpan ℝ (range q)) (hx : x ∈ affineSpan ℝ (range q))
    (hrk : C.coord r k ≠ 0) :
    ∑ i, replacementMap k (C.coord r) (C.coord x) i • Function.update q k r i = x := by
  rw [sum_smul_update, replacementMap_at k _ _ hrk]
  have hsum : (∑ i, replacementMap k (C.coord r) (C.coord x) i • q i) =
      x - (C.coord x k / C.coord r k) • r + (C.coord x k / C.coord r k) • q k := by
    simp only [replacementMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, add_smul, sub_smul, mul_smul,
      sum_add_distrib, sum_sub_distrib, ← smul_sum]
    rw [(C.reconstruct x hx).2, (C.reconstruct r hr).2]
    simp [Pi.single_apply]
  rw [hsum]
  module

theorem replacementChart_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Space} (C : BarycentricChart q) (k : ι) {r : Space}
    (hrk : C.coord r k ≠ 0) :
    ∃ B : BarycentricChart (Function.update q k r),
      B.coord = (replacementMap k (C.coord r)).toAffineMap.comp C.coord := by
  let D := (replacementMap k (C.coord r)).toAffineMap.comp C.coord
  obtain ⟨B, hB⟩ := barycentricChart_of_vertices (Function.update q k r) D (by
    intro j
    change replacementMap k (C.coord r) (C.coord (Function.update q k r j)) = _
    by_cases hj : j=k
    · subst j
      simp only [Function.update_self]
      exact replacementMap_self k _ hrk
    · rw [Function.update_of_ne hj, C.vertex]
      exact replacementMap_single k j _ hj)
  exact ⟨B, hB⟩

theorem replacement_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Space} (C : BarycentricChart q) (k : ι) {r : Space}
    (hrk : C.coord r k ≠ 0) : AffineIndependent ℝ (Function.update q k r) := by
  obtain ⟨B, _⟩ := replacementChart_exists C k hrk
  exact B.independent

theorem replacement_span_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Space} (C : BarycentricChart q) (k : ι) {r x : Space}
    (hr : r ∈ affineSpan ℝ (range q)) (hx : x ∈ affineSpan ℝ (range q))
    (hrk : C.coord r k ≠ 0) : x ∈ affineSpan ℝ (range (Function.update q k r)) := by
  have hs := replacementMap_sum k _ _ (C.reconstruct r hr).1 (C.reconstruct x hx).1
  have hp := replacementMap_reconstruct C k hr hx hrk
  rw [← hp, ← Finset.affineCombination_eq_linear_combination _ _ _ hs]
  exact affineCombination_mem_affineSpan hs _

theorem BarycentricChart.not_intrinsicFrontier_of_nonzero {ι : Type*} [Fintype ι]
    {q : ι → Space} (C : BarycentricChart q) {x : Space}
    (hcoord : ∀ i, C.coord x i ≠ 0) :
    x ∉ intrinsicFrontier ℝ (convexHull ℝ (range q)) := by
  intro hfront
  have hclosed : IsClosed (convexHull ℝ (range q)) :=
    ((Set.finite_range q).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hx := intrinsicFrontier_subset hclosed hfront
  have hspan := (convexHull_subset_affineSpan (𝕜 := ℝ) (range q)) hx
  have hpos : ∀ i, 0 < C.coord x i := fun i =>
    lt_of_le_of_ne (C.nonneg_of_mem_convexHull hx i) (hcoord i).symm
  have hri := (C.positive_iff_intrinsicInterior hspan).mp hpos
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hfront
  exact hfront.2 hri

theorem continuousAt_replacement_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Space} (C : BarycentricChart q) (k i : ι) (x r₀ : Space)
    (hden : C.coord r₀ k ≠ 0) :
    ContinuousAt (fun r => replacementMap k (C.coord r) (C.coord x) i) r₀ := by
  change ContinuousAt (fun r => C.coord x i - (C.coord x k / C.coord r k) * C.coord r i +
    (Pi.single k (C.coord x k / C.coord r k) : ι → ℝ) i) r₀
  have hd : ContinuousAt (fun r => C.coord x k / C.coord r k) r₀ :=
    continuousAt_const.div (((continuous_apply k).comp C.continuous).continuousAt) hden
  by_cases hi : i=k
  · simp only [hi, Pi.single_eq_same]
    exact (continuousAt_const.sub (hd.mul (((continuous_apply k).comp C.continuous).continuousAt))).add hd
  · simp only [Pi.single_eq_of_ne hi]
    exact (continuousAt_const.sub (hd.mul (((continuous_apply i).comp C.continuous).continuousAt))).add continuousAt_const

/-- Moving one vertex sufficiently little, within its original affine hull,
preserves strict interior membership and affine independence. -/
theorem eventually_positive_vertex_replacement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Space} (C : BarycentricChart q) (k : ι) {x : Space}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range q))) :
    ∀ᶠ r in 𝓝 (q k), C.coord r k ≠ 0 ∧
      (r ∈ affineSpan ℝ (range q) →
        AffineIndependent ℝ (Function.update q k r) ∧
        x ∈ intrinsicInterior ℝ (convexHull ℝ (range (Function.update q k r)))) := by
  have hxspan : x ∈ affineSpan ℝ (range q) :=
    (convexHull_subset_affineSpan (𝕜 := ℝ) (range q)) (intrinsicInterior_subset hx)
  have hpos := (C.positive_iff_intrinsicInterior hxspan).mpr hx
  have hk : C.coord (q k) k ≠ 0 := by simp [C.vertex]
  have hden : ∀ᶠ r in 𝓝 (q k), C.coord r k ≠ 0 :=
    ((continuous_apply k).comp C.continuous).continuousAt.eventually_ne hk
  have hcoord (i : ι) : ContinuousAt (fun r => replacementMap k (C.coord r) (C.coord x) i) (q k) := by
    change ContinuousAt (fun r => C.coord x i - (C.coord x k / C.coord r k) * C.coord r i +
      (Pi.single k (C.coord x k / C.coord r k) : ι → ℝ) i) (q k)
    have hd : ContinuousAt (fun r => C.coord x k / C.coord r k) (q k) :=
      continuousAt_const.div (((continuous_apply k).comp C.continuous).continuousAt) hk
    by_cases hi : i=k
    · simp only [hi, Pi.single_eq_same]
      exact (continuousAt_const.sub (hd.mul (((continuous_apply k).comp C.continuous).continuousAt))).add hd
    · simp only [Pi.single_eq_of_ne hi]
      exact (continuousAt_const.sub (hd.mul (((continuous_apply i).comp C.continuous).continuousAt))).add continuousAt_const
  have hpositive : ∀ᶠ r in 𝓝 (q k), ∀ i, 0 < replacementMap k (C.coord r) (C.coord x) i := by
    apply eventually_all.mpr
    intro i
    apply (hcoord i).eventually (IsOpen.mem_nhds isOpen_Ioi ?_)
    simpa [C.vertex, replacementMap_identity] using hpos i
  filter_upwards [hden, hpositive] with r hrk hrpos
  refine ⟨hrk, fun hr => ⟨replacement_independent C k hrk, ?_⟩⟩
  rw [← replacementMap_reconstruct C k hr hxspan hrk]
  exact positive_sum_mem_intrinsicInterior _ _ hrpos
    (replacementMap_sum k _ _ (C.reconstruct r hr).1 (C.reconstruct x hxspan).1)

end
end Trefoil.Hopf

/- Source module: HopfEdgeExtension -/
namespace Trefoil.Hopf
open Set Filter Topology

/-- Extend a source edge to the extreme point of the ring on its line. The
extreme point is approachable by original ring points off the line. -/
theorem ContinuousRing.extend_edge_and_escape (K : ContinuousRing) {p r : Space}
    (hr : r ∈ K.carrier) (hrp : r ≠ p) :
    ∃ t : ℝ, 1 ≤ t ∧ p+t • (r-p) ∈ K.carrier ∧
      p+t • (r-p) ∈ closure (K.carrier \ affineLine p (r-p)) := by
  have hv : r-p ≠ 0 := sub_ne_zero.mpr hrp
  obtain ⟨i, hi⟩ : ∃ i, (r-p) i ≠ 0 := by
    by_contra! h
    apply hv
    ext i
    exact h i
  let L := affineLine p (r-p)
  let f : Space → ℝ := fun x => (x i-p i)/(r-p) i
  have hf : Continuous f := by dsimp [f]; fun_prop
  have heval (t : ℝ) : f (p+t • (r-p)) = t := by
    change (p i+t*(r-p) i-p i)/(r-p) i = t
    field_simp
    <;> ring
  have hrL : r ∈ L := ⟨1, by simp⟩
  have hc : IsCompact (K.carrier ∩ L) := K.compact.inter_right (isClosed_affineLine p (r-p) i hi)
  obtain ⟨e, he, hmax⟩ := hc.exists_isMaxOn ⟨r, hr, hrL⟩ hf.continuousOn
  obtain ⟨t, rfl⟩ := he.2
  have ht : 1 ≤ t := by
    have h := hmax ⟨hr, hrL⟩
    change f r ≤ f (p+t • (r-p)) at h
    rw [heval, show f r = 1 by simpa using heval 1] at h
    exact h
  refine ⟨t, ht, he.1, K.escape_at_coordinate_max L f hf ?_ he hmax⟩
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  rw [heval, heval] at h
  rw [h]

theorem positive_triangle_enlarge_edge {p r z x : Space}
    (hx : inPositiveTriangle p r z x) {t : ℝ} (ht : 1 ≤ t) :
    inPositiveTriangle p (p+t • (r-p)) z x := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, hp⟩ := hx
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hinv : 0 ≤ 1-t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  refine ⟨α+β*(1-t⁻¹), β/t, γ,
    add_pos_of_pos_of_nonneg hα (mul_nonneg hβ.le hinv), div_pos hβ ht0, hγ, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    nlinarith
  · rw [hp]
    simp only [smul_add, smul_sub, smul_smul]
    have hcancel : β/t*t=β := div_mul_cancel₀ _ ht0.ne'
    rw [hcancel]
    module

theorem open_edge_enlarge {p r x : Space} (hx : inOpenBase p r x)
    {t : ℝ} (ht : 1 ≤ t) : inOpenBase p (p+t • (r-p)) x := by
  obtain ⟨s, hs0, hs1, hx⟩ := hx
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  refine ⟨s/t, div_pos hs0 ht0, (div_lt_one ht0).mpr (hs1.trans_le ht), ?_⟩
  rw [hx]
  simp only [smul_add, smul_sub, smul_smul]
  rw [div_mul_cancel₀ _ ht0.ne']
  module

end Trefoil.Hopf

/- Source module: HopfBoundaryPerturbation -/
namespace Trefoil.Hopf
open Set Finset Filter Topology

theorem triangle_zero_coordinate_mem_line {v : Fin 3 → Space}
    (C : BarycentricChart v) {r : Space} (hr : r ∈ affineSpan ℝ (range v))
    (hz : C.coord r 2 = 0) : r ∈ affineLine (v 0) (v 1-v 0) := by
  obtain ⟨hs, hp⟩ := C.reconstruct r hr
  simp only [Fin.sum_univ_three, hz, add_zero, zero_smul] at hs hp
  refine ⟨C.coord r 1, ?_⟩
  change v 0 + C.coord r 1 • (v 1-v 0) = r
  calc
    _ = C.coord r 0 • v 0 + C.coord r 1 • v 1 := by
      rw [show C.coord r 0 = 1-C.coord r 1 by linarith]
      module
    _ = r := hp

/-- The local boundary-avoidance step at a line-escape vertex. It chooses an
actual point of the original ring, retains the two other vertices, keeps the
interior point strictly inside, and removes the specified boundary point. -/
theorem ContinuousRing.perturb_boundary_edge (K : ContinuousRing)
    (v : Fin 3 → Space) (C : BarycentricChart v)
    (hplane : K.carrier ⊆ affineSpan ℝ (range v))
    (hescape : v 1 ∈ closure (K.carrier \ affineLine (v 0) (v 1-v 0)))
    {x y : Space} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)))
    (hy0 : 0 < C.coord y 0) (hy1 : 0 < C.coord y 1) (hy2 : C.coord y 2 = 0)
    (U : Set Space) (hU : U ∈ 𝓝 (v 1)) :
    ∃ r ∈ K.carrier ∩ U,
      AffineIndependent ℝ (Function.update v 1 r) ∧
      x ∈ intrinsicInterior ℝ (convexHull ℝ (range (Function.update v 1 r))) ∧
      y ∉ intrinsicFrontier ℝ (convexHull ℝ (range (Function.update v 1 r))) := by
  have hden : C.coord (v 1) 1 ≠ 0 := by simp [C.vertex]
  have hp0 : ∀ᶠ r in 𝓝 (v 1), 0 < replacementMap 1 (C.coord r) (C.coord y) 0 := by
    apply (continuousAt_replacement_coordinate C 1 0 y (v 1) hden).eventually
      (IsOpen.mem_nhds isOpen_Ioi ?_)
    simpa [C.vertex, replacementMap_identity] using hy0
  have hp1 : ∀ᶠ r in 𝓝 (v 1), 0 < replacementMap 1 (C.coord r) (C.coord y) 1 := by
    apply (continuousAt_replacement_coordinate C 1 1 y (v 1) hden).eventually
      (IsOpen.mem_nhds isOpen_Ioi ?_)
    simpa [C.vertex, replacementMap_identity] using hy1
  have hgood := (eventually_positive_vertex_replacement C 1 hx).and (hp0.and (hp1.and hU))
  obtain ⟨r, hrGood, hrK, hrLine⟩ := (mem_closure_iff_nhds.mp hescape) _ hgood
  obtain ⟨hrden, hrstable⟩ := hrGood.1
  have hrplane := hplane hrK
  have hr2 : C.coord r 2 ≠ 0 := fun hz => hrLine (triangle_zero_coordinate_mem_line C hrplane hz)
  obtain ⟨B, hB⟩ := replacementChart_exists C 1 hrden
  refine ⟨r, ⟨hrK, hrGood.2.2.2⟩, (hrstable hrplane).1, (hrstable hrplane).2,
    B.not_intrinsicFrontier_of_nonzero ?_⟩
  intro i
  rw [hB]
  change replacementMap 1 (C.coord r) (C.coord y) i ≠ 0
  fin_cases i
  · exact hrGood.2.1.ne'
  · exact hrGood.2.2.1.ne'
  · change C.coord y 2 - (C.coord y 1 / C.coord r 1) * C.coord r 2 +
      (Pi.single 1 (C.coord y 1 / C.coord r 1) : Fin 3 → ℝ) 2 ≠ 0
    simp only [Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), hy2,
      zero_sub, add_zero, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero hy1.ne' hrden) hr2

theorem affineLine_smul_direction (p u : Space) {t : ℝ} (ht : t ≠ 0) :
    affineLine p (t • u) = affineLine p u := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s*t, by simp [smul_smul]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s/t, ?_⟩
    simp [smul_smul, div_mul_cancel₀ _ ht]

theorem BarycentricChart.coord_edge (v : Fin 3 → Space) (C : BarycentricChart v) (t : ℝ) :
    C.coord (v 0+t • (v 1-v 0)) = ![1-t,t,0] := by
  have h := C.coord.apply_lineMap (v 0) (v 1) t
  rw [AffineMap.lineMap_apply_module' (v 0) (v 1) t, AffineMap.lineMap_apply_module] at h
  rw [add_comm] at h
  rw [h, C.vertex, C.vertex]
  ext i
  fin_cases i <;> simp [Pi.single_apply]

theorem positiveTriangle_intrinsicInterior {p r z x : Space}
    (hx : inPositiveTriangle p r z x) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (range ![p,r,z])) := by
  obtain ⟨α,β,γ,hα,hβ,hγ,hs,hp⟩ := hx
  have h := positive_sum_mem_intrinsicInterior ![p,r,z] ![α,β,γ]
    (by intro i; fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using hs)
  simpa [Fin.sum_univ_three, ← hp] using h

/-- Complete edge-interior boundary avoidance, including the extension to an
extreme source point. Both fixed vertices are retained. -/
theorem ContinuousRing.avoid_open_edge_boundary (K : ContinuousRing)
    (v : Fin 3 → Space) (hv : AffineIndependent ℝ v) (hsource : ∀ i, v i ∈ K.carrier)
    (hplane : K.carrier ⊆ affineSpan ℝ (range v)) {x y : Space}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)))
    (hy : inOpenBase (v 0) (v 1) y) :
    ∃ w : Fin 3 → Space, w 0 = v 0 ∧ w 2 = v 2 ∧ (∀ i, w i ∈ K.carrier) ∧
      AffineIndependent ℝ w ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (range w)) ∧
      y ∉ intrinsicFrontier ℝ (convexHull ℝ (range w)) := by
  classical
  obtain ⟨C⟩ := barycentricChart_exists v hv
  have hne : v 1 ≠ v 0 := hv.injective.ne (by decide)
  obtain ⟨t, ht, hsourceE, hescape⟩ := K.extend_edge_and_escape (hsource 1) hne
  let e := v 0+t • (v 1-v 0)
  let v' := Function.update v 1 e
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have he1 : C.coord e 1 = t := by rw [C.coord_edge]; rfl
  have heSpan : e ∈ affineSpan ℝ (range v) := by
    have hm (i : Fin 3) := subset_affineSpan ℝ (range v) (mem_range_self i)
    simpa [e, add_comm] using (affineSpan ℝ (range v)).smul_vsub_vadd_mem t (hm 1) (hm 0) (hm 0)
  have hek : C.coord e 1 ≠ 0 := by rw [he1]; exact ht0.ne'
  obtain ⟨B, hB⟩ := replacementChart_exists C 1 hek
  have hplane' : K.carrier ⊆ affineSpan ℝ (range v') :=
    fun r hr => replacement_span_mem C 1 heSpan (hplane hr) hek
  have hxSpan := (convexHull_subset_affineSpan (𝕜 := ℝ) (range v)) (intrinsicInterior_subset hx)
  have hxPos := (C.positive_iff_intrinsicInterior hxSpan).mpr hx
  obtain ⟨hs, hp⟩ := C.reconstruct x hxSpan
  have hxTri : inPositiveTriangle (v 0) (v 1) (v 2) x := by
    refine ⟨C.coord x 0, C.coord x 1, C.coord x 2, hxPos 0, hxPos 1, hxPos 2, ?_, ?_⟩
    · simpa [Fin.sum_univ_three] using hs
    · simpa [Fin.sum_univ_three] using hp.symm
  have hv'tuple : v' = ![v 0,e,v 2] := by ext i; fin_cases i <;> simp [v']
  have hx' : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v')) := by
    rw [hv'tuple]
    exact positiveTriangle_intrinsicInterior (positive_triangle_enlarge_edge hxTri ht)
  have hescape' : v' 1 ∈ closure (K.carrier \ affineLine (v' 0) (v' 1-v' 0)) := by
    have heSub : e-v 0 = t • (v 1-v 0) := by dsimp [e]; abel
    simpa only [v', Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      heSub, affineLine_smul_direction _ _ ht0.ne'] using hescape
  have hy' : inOpenBase (v' 0) (v' 1) y := by
    simpa [v', e] using open_edge_enlarge hy ht
  obtain ⟨s, hs0, hs1, hyEq⟩ := hy'
  have hyC : B.coord y = ![1-s,s,0] := by
    have hyEq' : y = v' 0+s • (v' 1-v' 0) := by rw [hyEq]; module
    rw [hyEq', B.coord_edge]
  obtain ⟨r, hr, hind, hxNew, hyNew⟩ := K.perturb_boundary_edge v' B hplane' hescape' hx'
    (by rw [hyC]; dsimp; linarith) (by rw [hyC]; exact hs0) (by rw [hyC]; rfl)
    univ Filter.univ_mem
  refine ⟨Function.update v' 1 r, ?_, ?_, ?_, hind, hxNew, hyNew⟩
  · simp [v']
  · simp [v']
  · intro i
    by_cases hi : i=1
    · subst i; simpa using hr.1
    · simpa [v', Function.update_of_ne hi] using hsource i

theorem ContinuousRing.punctured_closure (K : ContinuousRing) {e : Space} (he : e ∈ K.carrier) :
    e ∈ closure (K.carrier \ {e}) := by
  apply K.escape_at_coordinate_max {e} (fun _ => 0) continuous_const
    (fun x hx y hy _ => (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)
    ⟨he, mem_singleton e⟩
  intro x hx
  rfl

theorem ContinuousRing.move_vertex_off_point (K : ContinuousRing)
    (v : Fin 3 → Space) (hv : AffineIndependent ℝ v) (hsource : ∀ i, v i ∈ K.carrier)
    (hplane : K.carrier ⊆ affineSpan ℝ (range v)) {x : Space}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v))) (k : Fin 3) (hk : k ≠ 0) :
    ∃ w : Fin 3 → Space, w 0 = v 0 ∧ (∀ i, w i ∈ K.carrier) ∧
      AffineIndependent ℝ w ∧ K.carrier ⊆ affineSpan ℝ (range w) ∧
      x ∈ intrinsicInterior ℝ (convexHull ℝ (range w)) ∧ (∀ i, w i ≠ v k) := by
  classical
  obtain ⟨C⟩ := barycentricChart_exists v hv
  have hgood := eventually_positive_vertex_replacement C k hx
  obtain ⟨r, hrGood, hrK, hrne⟩ := (mem_closure_iff_nhds.mp (K.punctured_closure (hsource k))) _ hgood
  have hrplane := hplane hrK
  refine ⟨Function.update v k r, ?_, ?_, (hrGood.2 hrplane).1, ?_, (hrGood.2 hrplane).2, ?_⟩
  · exact Function.update_of_ne hk.symm r v
  · intro i
    by_cases hi : i=k
    · subst i; simpa using hrK
    · simpa [Function.update_of_ne hi] using hsource i
  · exact fun z hz => replacement_span_mem C k hrplane (hplane hz) hrGood.1
  · intro i
    by_cases hi : i=k
    · subst i; simpa using hrne
    · simpa [Function.update_of_ne hi] using hv.injective.ne hi

theorem triangle_boundary_open_edge (v : Fin 3 → Space) (C : BarycentricChart v) {y : Space}
    (hy : y ∈ intrinsicFrontier ℝ (convexHull ℝ (range v))) (hne : ∀ i, y ≠ v i) :
    inOpenBase (v 1) (v 2) y ∨ inOpenBase (v 0) (v 2) y ∨ inOpenBase (v 0) (v 1) y := by
  have hclosed := ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hyHull := intrinsicFrontier_subset hclosed hy
  have hySpan := (convexHull_subset_affineSpan (𝕜 := ℝ) (range v)) hyHull
  have hnonneg := C.nonneg_of_mem_convexHull hyHull
  obtain ⟨hs, hp⟩ := C.reconstruct y hySpan
  have hzero : ∃ k, C.coord y k = 0 := by
    by_contra! h
    exact C.not_intrinsicFrontier_of_nonzero h hy
  obtain ⟨k, hk⟩ := hzero
  have hpos : ∀ i, i ≠ k → 0 < C.coord y i := by
    intro i hi
    by_contra! hn
    have hiz : C.coord y i = 0 := le_antisymm hn (hnonneg i)
    fin_cases k <;> fin_cases i <;>
      simp_all [Fin.sum_univ_three, Fin.forall_fin_succ]
  simp only [Fin.sum_univ_three] at hs hp
  fin_cases k
  · left
    change C.coord y 0 = 0 at hk
    have h1 := hpos 1 (by decide)
    have h2 := hpos 2 (by decide)
    refine ⟨C.coord y 2, h2, ?_, ?_⟩
    · linarith
    · calc
        y = C.coord y 1 • v 1 + C.coord y 2 • v 2 := by simpa [hk] using hp.symm
        _ = _ := by rw [show C.coord y 1 = 1-C.coord y 2 by linarith]
  · right; left
    change C.coord y 1 = 0 at hk
    have h0 := hpos 0 (by decide)
    have h2 := hpos 2 (by decide)
    refine ⟨C.coord y 2, h2, ?_, ?_⟩
    · linarith
    · calc
        y = C.coord y 0 • v 0 + C.coord y 2 • v 2 := by simpa [hk] using hp.symm
        _ = _ := by rw [show C.coord y 0 = 1-C.coord y 2 by linarith]
  · right; right
    change C.coord y 2 = 0 at hk
    have h0 := hpos 0 (by decide)
    have h1 := hpos 1 (by decide)
    refine ⟨C.coord y 1, h1, ?_, ?_⟩
    · linarith
    · calc
        y = C.coord y 0 • v 0 + C.coord y 1 • v 1 := by simpa [hk] using hp.symm
        _ = _ := by rw [show C.coord y 0 = 1-C.coord y 1 by linarith]

theorem ContinuousRing.avoid_reindexed_open_edge (K : ContinuousRing)
    (v : Fin 3 → Space) (hv : AffineIndependent ℝ v) (hsource : ∀ i, v i ∈ K.carrier)
    (hplane : K.carrier ⊆ affineSpan ℝ (range v)) {x y : Space}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)))
    (e : Fin 3 ≃ Fin 3) (he : e 1 ≠ 0) (hy : inOpenBase (v (e 0)) (v (e 1)) y) :
    ∃ w : Fin 3 → Space, w 0 = v 0 ∧ (∀ i, w i ∈ K.carrier) ∧
      AffineIndependent ℝ w ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (range w)) ∧
      y ∉ intrinsicFrontier ℝ (convexHull ℝ (range w)) := by
  have hrange : range (v ∘ e) = range v := e.surjective.range_comp v
  obtain ⟨w, h0, h2, hsrc, hind, hinside, hout⟩ := K.avoid_open_edge_boundary (v ∘ e)
    (hv.comp_embedding e.toEmbedding) (fun i => hsource (e i))
    (by rwa [hrange]) (by rwa [hrange]) hy
  have hfixed : ∀ i, i ≠ 1 → w i = v (e i) := by
    intro i hi
    fin_cases i <;> simp_all
  have hne : e.symm 0 ≠ 1 := by
    intro h
    apply he
    rw [← h, e.apply_symm_apply]
  refine ⟨w ∘ e.symm, ?_, fun i => hsrc (e.symm i), hind.comp_embedding e.symm.toEmbedding, ?_, ?_⟩
  · change w (e.symm 0) = v 0
    rw [hfixed _ hne, e.apply_symm_apply]
  · rwa [e.symm.surjective.range_comp]
  · rwa [e.symm.surjective.range_comp]

theorem ContinuousRing.avoid_boundary_nonvertex (K : ContinuousRing)
    (v : Fin 3 → Space) (hv : AffineIndependent ℝ v) (hsource : ∀ i, v i ∈ K.carrier)
    (hplane : K.carrier ⊆ affineSpan ℝ (range v)) {x y : Space}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v))) (hne : ∀ i, y ≠ v i) :
    ∃ w : Fin 3 → Space, w 0 = v 0 ∧ (∀ i, w i ∈ K.carrier) ∧
      AffineIndependent ℝ w ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (range w)) ∧
      y ∉ intrinsicFrontier ℝ (convexHull ℝ (range w)) := by
  classical
  by_cases hy : y ∈ intrinsicFrontier ℝ (convexHull ℝ (range v))
  · obtain ⟨C⟩ := barycentricChart_exists v hv
    rcases triangle_boundary_open_edge v C hy hne with h | h | h
    · apply K.avoid_reindexed_open_edge v hv hsource hplane hx
        ((Equiv.swap 0 1).trans (Equiv.swap 0 2))
      · decide
      · simpa [Equiv.swap_apply_def] using h
    · apply K.avoid_reindexed_open_edge v hv hsource hplane hx (Equiv.swap 1 2)
      · decide
      · simpa [Equiv.swap_apply_def] using h
    · exact K.avoid_reindexed_open_edge v hv hsource hplane hx (Equiv.refl _) (by decide) h
  · exact ⟨v, rfl, hsource, hv, hx, hy⟩

/-- Full anchor-preserving boundary avoidance (manuscript Lemma 10). The ring
lies in the triangle's affine plane; the point to avoid need only differ from
the retained anchor. Vertex coincidences are handled by a preliminary move. -/
theorem ContinuousRing.avoid_triangle_boundary (K : ContinuousRing)
    (v : Fin 3 → Space) (hv : AffineIndependent ℝ v) (hsource : ∀ i, v i ∈ K.carrier)
    (hplane : K.carrier ⊆ affineSpan ℝ (range v)) {x y : Space}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v))) (hne : y ≠ v 0) :
    ∃ w : Fin 3 → Space, w 0 = v 0 ∧ (∀ i, w i ∈ K.carrier) ∧
      AffineIndependent ℝ w ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (range w)) ∧
      y ∉ intrinsicFrontier ℝ (convexHull ℝ (range w)) := by
  classical
  by_cases hvertex : ∃ k, y = v k
  · obtain ⟨k, rfl⟩ := hvertex
    have hk : k ≠ 0 := fun h => hne (congrArg v h)
    obtain ⟨w, hw0, hwsrc, hwind, hwplane, hwinside, hwne⟩ :=
      K.move_vertex_off_point v hv hsource hplane hx k hk
    obtain ⟨u, hu0, husrc, huind, huinside, huout⟩ :=
      K.avoid_boundary_nonvertex w hwind hwsrc hwplane hwinside (fun i => (hwne i).symm)
    exact ⟨u, hu0.trans hw0, husrc, huind, huinside, huout⟩
  · apply K.avoid_boundary_nonvertex v hv hsource hplane hx
    exact fun i h => hvertex ⟨i,h⟩

end Trefoil.Hopf

/- Source module: HopfContinuousExtraction -/
namespace Trefoil.Hopf
open Set

theorem triangle_spans_planar_ring (K : ContinuousRing) (v : Fin 3 → Space)
    (hv : AffineIndependent ℝ v) (hsource : ∀ i, v i ∈ K.carrier)
    (hplanar : Module.finrank ℝ (vectorSpan ℝ K.carrier) ≤ 2) :
    affineSpan ℝ (range v) = affineSpan ℝ K.carrier := by
  have hsub : range v ⊆ K.carrier := by rintro x ⟨i,rfl⟩; exact hsource i
  have hdimv : Module.finrank ℝ (vectorSpan ℝ (range v)) = 2 :=
    hv.finrank_vectorSpan (by simp)
  have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  have hdim : Module.finrank ℝ (vectorSpan ℝ K.carrier) = 2 := by omega
  apply hv.affineSpan_eq_of_le_of_card_eq_finrank_add_one (affineSpan_mono ℝ hsub)
  rw [direction_affineSpan, hdim]
  simp

/-- Planar extraction with boundary avoidance, directly from the continuous
ring and an intrinsic-interior point. No triangle or perturbation witness is
assumed as input. -/
theorem ContinuousRing.anchored_triangle_avoiding_boundary (K : ContinuousRing)
    {a b y : Space} (hb : b ∈ K.carrier)
    (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ K.carrier)) (hab : a ≠ b)
    (hplanar : Module.finrank ℝ (vectorSpan ℝ K.carrier) ≤ 2) (hy : y ≠ b) :
    ∃ v : Fin 3 → Space, v 0 = b ∧ (∀ i, v i ∈ K.carrier) ∧
      AffineIndependent ℝ v ∧ a ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) ∧
      y ∉ intrinsicFrontier ℝ (convexHull ℝ (range v)) := by
  obtain ⟨v, hv0, hvsrc, _, hvind, hvin⟩ := K.anchored_triangle hb ha hab hplanar
  have hplane : K.carrier ⊆ affineSpan ℝ (range v) := by
    rw [triangle_spans_planar_ring K v hvind hvsrc hplanar]
    exact subset_affineSpan ℝ K.carrier
  obtain ⟨w, hw0, hwsrc, hwind, hwin, hwout⟩ := K.avoid_triangle_boundary v hvind hvsrc hplane hvin
    (by rwa [hv0])
  exact ⟨w, hw0.trans hv0, hwsrc, hwind, hwin, hwout⟩

/-- A concrete independent simplex inscribed in a source ring, with a
prescribed anchor and a prescribed point strictly inside. -/
def AnchoredInscribedSimplex (K : ContinuousRing) (anchor inside : Space) (n : ℕ) : Prop :=
  ∃ v : Fin (n+1) → Space, v 0 = anchor ∧ (∀ i, v i ∈ K.carrier) ∧
    (∀ i, i ≠ 0 → v i ∉ affineLine anchor (inside-anchor)) ∧
    AffineIndependent ℝ v ∧ inside ∈ intrinsicInterior ℝ (convexHull ℝ (range v))

/-- Connects the extraction lemmas to the original nonsplit continuous-ring
hypotheses: the two inscribed simplices contain each other's anchors. -/
theorem continuous_nonsplit_mutual_simplices (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier)
    (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier) :
    ∃ a ∈ A.carrier, ∃ b ∈ B.carrier, a ≠ b ∧
      ∃ n m : ℕ, (n=2 ∨ n=3) ∧ (m=2 ∨ m=3) ∧
        n ≤ Module.finrank ℝ (vectorSpan ℝ A.carrier) ∧
        m ≤ Module.finrank ℝ (vectorSpan ℝ B.carrier) ∧
        AnchoredInscribedSimplex A a b n ∧ AnchoredInscribedSimplex B b a m := by
  obtain ⟨⟨b,hbB,hbA⟩,⟨a,haA,haB⟩⟩ := continuousRing_mutual_hull_interiors A B apart nonsplit
  have hab : a ≠ b := by intro h; subst b; exact Set.disjoint_left.mp apart haA hbB
  obtain ⟨n,hn,hnd,v,hv⟩ := A.anchored_triangle_or_tetrahedron haA hbA hab.symm
  obtain ⟨m,hm,hmd,w,hw⟩ := B.anchored_triangle_or_tetrahedron hbB haB hab
  exact ⟨a,haA,b,hbB,hab,n,m,hn,hm,hnd,hmd,⟨v,hv⟩,⟨w,hw⟩⟩

/-- The planar branch now starts directly from nonsplitness: after choosing
mutual anchors, any prescribed non-anchor point can be kept off the boundary
of the inscribed triangle while the other component's anchor stays inside. -/
theorem continuous_nonsplit_planar_triangle (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier)
    (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (hplanar : Module.finrank ℝ (vectorSpan ℝ A.carrier) ≤ 2) :
    ∃ a ∈ A.carrier, ∃ b ∈ B.carrier,
      a ∈ intrinsicInterior ℝ (convexHull ℝ B.carrier) ∧
      ∀ y : Space, y ≠ a → ∃ v : Fin 3 → Space,
        v 0 = a ∧ (∀ i, v i ∈ A.carrier) ∧ AffineIndependent ℝ v ∧
        b ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) ∧
        y ∉ intrinsicFrontier ℝ (convexHull ℝ (range v)) := by
  obtain ⟨⟨b,hbB,hbA⟩,⟨a,haA,haB⟩⟩ := continuousRing_mutual_hull_interiors A B apart nonsplit
  have hba : b ≠ a := by intro h; subst b; exact Set.disjoint_left.mp apart haA hbB
  exact ⟨a,haA,b,hbB,haB,fun y hy =>
    A.anchored_triangle_avoiding_boundary haA hbA hba hplanar hy⟩

end Trefoil.Hopf

/- Source module: HopfBoundaryCrossing -/
namespace Trefoil.Hopf
open Set Finset

theorem BarycentricChart.mem_convexHull_iff {ι : Type*} [Fintype ι]
    {v : ι → Space} (C : BarycentricChart v) {x : Space}
    (hx : x ∈ affineSpan ℝ (range v)) :
    x ∈ convexHull ℝ (range v) ↔ ∀ i, 0 ≤ C.coord x i := by
  constructor
  · exact C.nonneg_of_mem_convexHull
  · intro hn
    obtain ⟨hs,hp⟩ := C.reconstruct x hx
    exact mem_convexHull_of_exists_fintype (C.coord x) v hn hs (fun i => mem_range_self i) hp

theorem BarycentricChart.frontier_iff {ι : Type*} [Fintype ι]
    {v : ι → Space} (C : BarycentricChart v) {x : Space}
    (hx : x ∈ affineSpan ℝ (range v)) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (range v)) ↔
      (∀ i, 0 ≤ C.coord x i) ∧ ∃ i, C.coord x i = 0 := by
  classical
  have hc : IsClosed (convexHull ℝ (range v)) :=
    ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [← intrinsicClosure_sdiff_intrinsicInterior, intrinsicClosure_eq_closure, hc.closure_eq,
    mem_sdiff, C.mem_convexHull_iff hx, ← C.positive_iff_intrinsicInterior hx]
  constructor
  · rintro ⟨hn,hnot⟩
    push_neg at hnot
    obtain ⟨i,hi⟩ := hnot
    exact ⟨hn,i,le_antisymm hi (hn i)⟩
  · rintro ⟨hn,i,hi⟩
    exact ⟨hn, fun hp => (hp i).ne' hi⟩

/-- The scalar pivot becomes an actual first boundary hit of a simplex. -/
theorem simplex_first_boundary_hit {ι : Type*} [Fintype ι]
    (v : ι → Space) (hv : AffineIndependent ℝ v) {p q : Space}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (range v)))
    (hqSpan : q ∈ affineSpan ℝ (range v)) (hq : q ∉ convexHull ℝ (range v)) :
    ∃ r ∈ openSegment ℝ p q, r ∈ intrinsicFrontier ℝ (convexHull ℝ (range v)) := by
  classical
  obtain ⟨C⟩ := barycentricChart_exists v hv
  have hpSpan := (convexHull_subset_affineSpan (𝕜 := ℝ) (range v)) (intrinsicInterior_subset hp)
  have hpC := (C.positive_iff_intrinsicInterior hpSpan).mpr hp
  have hqC : ∃ i, C.coord q i < 0 := by
    by_contra! h
    exact hq ((C.mem_convexHull_iff hqSpan).mpr h)
  obtain ⟨t,k,ht0,ht1,hn,hz,_⟩ := first_boundary_coordinates (C.coord p) (C.coord q) hpC hqC
  let r := (1-t) • p+t • q
  have hrSeg : r ∈ openSegment ℝ p q := ⟨1-t,t,by linarith,ht0,by ring,rfl⟩
  have hrSpan : r ∈ affineSpan ℝ (range v) :=
    (affineSpan ℝ (range v)).convex.segment_subset hpSpan hqSpan (openSegment_subset_segment ℝ p q hrSeg)
  have hrC : C.coord r = (1-t) • C.coord p+t • C.coord q := by
    simpa only [AffineMap.lineMap_apply_module] using C.coord.apply_lineMap p q t
  refine ⟨r,hrSeg,(C.frontier_iff hrSpan).mpr ⟨?_,k,?_⟩⟩
  · intro i
    simpa only [hrC, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hn i
  · simpa only [hrC, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hz

/-- The geometric reduction in manuscript Lemma 4: an inside/outside section
produces two mutual boundary/interior piercing points. Ambient Hopf recognition
is supplied by section_produces_hopf later in this combined file. -/
theorem section_produces_mutual_piercings (R B : Fin 3 → Space)
    (hB : AffineIndependent ℝ B) {p q : Space}
    (hpR : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)))
    (hpB : p ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hqSpan : q ∈ affineSpan ℝ (range B)) (hqB : q ∉ convexHull ℝ (range B))
    (hsection : openSegment ℝ p q ⊆ intrinsicInterior ℝ (convexHull ℝ (range R))) :
    ∃ r, r ∈ intrinsicFrontier ℝ (convexHull ℝ (range B)) ∩
      intrinsicInterior ℝ (convexHull ℝ (range R)) ∧
      p ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)) ∩
        intrinsicInterior ℝ (convexHull ℝ (range B)) := by
  obtain ⟨r,hrSeg,hrB⟩ := simplex_first_boundary_hit B hB hpB hqSpan hqB
  exact ⟨r,⟨hrB,hsection hrSeg⟩,⟨hpR,hpB⟩⟩

end Trefoil.Hopf

/- Source module: HopfTriangleRecognition -/

/-!
Continuation of checkpoint 03. Geometric interfaces use actual convex hulls,
relative frontiers and ambient isotopies. No new mathematical axioms.
-/
namespace Trefoil.Hopf
open Set Topology
noncomputable section

theorem det3_add_left (u v w z : Space) :
    det3 (u+v) w z = det3 u w z + det3 v w z := by
  simp [det3, PiLp.add_apply]; ring

theorem det3_smul_left (t : ℝ) (u v w : Space) :
    det3 (t • u) v w = t * det3 u v w := by
  simp [det3, PiLp.smul_apply]; ring

theorem det3_add_right (u v w z : Space) :
    det3 u v (w+z) = det3 u v w + det3 u v z := by
  simp [det3, PiLp.add_apply]; ring

theorem det3_smul_right (t : ℝ) (u v w : Space) :
    det3 u v (t • w) = t * det3 u v w := by
  simp [det3, PiLp.smul_apply]; ring

theorem det3_swap_left (u v w : Space) : det3 v u w = -det3 u v w := by
  simp [det3]; ring

@[simp] theorem det3_self_left (u v : Space) : det3 u u v = 0 := by
  simp [det3]; ring

@[simp] theorem det3_self_outer (u v : Space) : det3 u v u = 0 := by
  simp [det3]; ring

@[simp] theorem det3_zero_left (u v : Space) : det3 0 u v = 0 := by simp [det3]
@[simp] theorem det3_zero_right (u v : Space) : det3 u v 0 = 0 := by simp [det3]

/-- An explicit barycentric chart from a transverse determinant. -/
def transverseTriangleCoordinates (a b c n : Space) : Space →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun := fun x => ![1 - det3 (x-a) n (c-a) / det3 (b-a) n (c-a) -
    det3 (b-a) n (x-a) / det3 (b-a) n (c-a),
    det3 (x-a) n (c-a) / det3 (b-a) n (c-a),
    det3 (b-a) n (x-a) / det3 (b-a) n (c-a)]
  linear :=
    { toFun := fun x => ![-det3 x n (c-a) / det3 (b-a) n (c-a) -
        det3 (b-a) n x / det3 (b-a) n (c-a),
        det3 x n (c-a) / det3 (b-a) n (c-a),
        det3 (b-a) n x / det3 (b-a) n (c-a)]
      map_add' := by
        intro x y; ext i; fin_cases i <;>
          simp [det3_add_left, det3_add_right] <;> ring
      map_smul' := by
        intro t x; ext i; fin_cases i <;>
          simp [det3_smul_left, det3_smul_right] <;> ring }
  map_vadd' := by
    intro p v
    have h : v + p - a = v + (p-a) := by module
    ext i; fin_cases i <;>
      simp [vadd_eq_add, h, det3_add_left, det3_add_right] <;> ring

theorem triangle_independent_of_det (a b c n : Space)
    (h : det3 (b-a) n (c-a) ≠ 0) : AffineIndependent ℝ ![a,b,c] := by
  obtain ⟨C, _⟩ := barycentricChart_of_vertices ![a,b,c]
    (transverseTriangleCoordinates a b c n) (by
      intro i; ext j; fin_cases i <;> fin_cases j <;>
        simp [transverseTriangleCoordinates, h, Pi.single_apply])
  exact C.independent

/-- A strict base point is on the actual relative frontier of its triangle. -/
theorem openBase_intrinsicFrontier {a b c p : Space}
    (h : AffineIndependent ℝ ![a,b,c]) (hp : inOpenBase a b p) :
    p ∈ intrinsicFrontier ℝ (convexHull ℝ (range ![a,b,c])) := by
  obtain ⟨C⟩ := barycentricChart_exists ![a,b,c] h
  obtain ⟨t, ht, ht1, rfl⟩ := hp
  have he : (1-t) • a + t • b = a + t • (b-a) := by module
  rw [he]
  have hm : a+t • (b-a) ∈ convexHull ℝ (range ![a,b,c]) := by
    rw [← he]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
      (by linarith) ht.le (by ring)
  apply (C.frontier_iff (convexHull_subset_affineSpan (𝕜 := ℝ) _ hm)).mpr
  have hcoord : C.coord (a+t • (b-a)) = ![1-t,t,0] := C.coord_edge ![a,b,c] t
  rw [hcoord]
  exact ⟨by intro i; fin_cases i <;> simp <;> linarith, 2, by simp⟩

/-- The certificate now yields two nondegenerate triangles and actual mutual
relative-frontier/interior points, rather than only positive coordinate data. -/
theorem crossing_certificate_geometric (a b c d z q : Space)
    (h : CrossingCertificate a b c d z q) :
    AffineIndependent ℝ ![a,b,z] ∧ AffineIndependent ℝ ![c,d,q] ∧
    ∃ p r : Space,
      p ∈ intrinsicFrontier ℝ (convexHull ℝ (range ![a,b,z])) ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (range ![c,d,q])) ∧
      r ∈ intrinsicFrontier ℝ (convexHull ℝ (range ![c,d,q])) ∧
      r ∈ intrinsicInterior ℝ (convexHull ℝ (range ![a,b,z])) := by
  have hDR : det3 (b-a) (d-c) (z-a) ≠ 0 := by
    intro hz
    have hx := h.2.1
    rw [hz, mul_zero] at hx
    exact (lt_irrefl 0) hx
  have hDB : det3 (b-a) (d-c) (q-c) ≠ 0 := by
    intro hz
    have hx := h.1
    rw [hz, mul_zero] at hx
    exact (lt_irrefl 0) hx
  have hR := triangle_independent_of_det a b z (d-c) hDR
  have hB := triangle_independent_of_det c d q (b-a)
    (by rw [det3_swap_left]; exact neg_ne_zero.mpr hDB)
  obtain ⟨p,r,hpR,hpB,hrB,hrR⟩ := crossing_certificate_piercings a b c d z q h
  exact ⟨hR,hB,p,r,openBase_intrinsicFrontier hR hpR,
    positiveTriangle_intrinsicInterior hpB,openBase_intrinsicFrontier hB hrB,
    positiveTriangle_intrinsicInterior hrR⟩

theorem intrinsicInterior_linear_image
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (s : Set V) :
    intrinsicInterior ℝ (f '' s) = f '' intrinsicInterior ℝ s := by
  let e := LinearEquiv.ofInjective f hf
  let i := f.range.subtypeₗᵢ.toAffineIsometry
  have he : f '' s = i '' (e.toAffineEquiv '' s) := by
    rw [image_image]; rfl
  rw [he, i.intrinsicInterior_image, e.toAffineEquiv.intrinsicInterior_image,
    image_image]
  rfl

theorem intrinsicFrontier_linear_image
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (s : Set V) :
    intrinsicFrontier ℝ (f '' s) = f '' intrinsicFrontier ℝ s := by
  let e := LinearEquiv.ofInjective f hf
  let i := f.range.subtypeₗᵢ.toAffineIsometry
  have he : f '' s = i '' (e.toAffineEquiv '' s) := by
    rw [image_image]; rfl
  rw [he, i.intrinsicFrontier_image, e.toAffineEquiv.intrinsicFrontier_image,
    image_image]
  rfl

theorem intrinsicInterior_eq_interior_of_span_top
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Set V) (h : affineSpan ℝ s = ⊤) :
    intrinsicInterior ℝ s = interior s := by
  apply Set.Subset.antisymm _ interior_subset_intrinsicInterior
  apply interior_maximal intrinsicInterior_subset
  unfold intrinsicInterior
  apply IsOpen.isOpenMap_subtype_val _ _ isOpen_interior
  simpa [h] using (isOpen_univ : IsOpen (univ : Set V))

theorem intrinsicFrontier_eq_frontier_of_span_top
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (h : affineSpan ℝ s = ⊤) :
    intrinsicFrontier ℝ s = frontier s := by
  rw [← intrinsicClosure_sdiff_intrinsicInterior, intrinsicClosure_eq_closure,
    intrinsicInterior_eq_interior_of_span_top s h, frontier]

def redLinear : Diagram.Plane →ₗ[ℝ] Space where
  toFun := redPoint
  map_add' := by intro x y; ext i; fin_cases i <;> simp [redPoint, Diagram.liftPoint]
  map_smul' := by intro t x; ext i; fin_cases i <;> simp [redPoint, Diagram.liftPoint]

theorem redLinear_injective : Function.Injective redLinear := by
  intro x y h
  exact Prod.ext (congrArg (fun v : Space => v 0) h) (congrArg (fun v : Space => v 1) h)

def blueAffine : Space ≃ᵃ[ℝ] Space where
  toEquiv := blueSwapHomeomorph.toEquiv
  linear :=
    { toFun := fun x => !₂[-x 0,x 2,x 1]
      invFun := fun x => !₂[-x 0,x 2,x 1]
      left_inv := by intro x; ext i; fin_cases i <;> simp
      right_inv := by intro x; ext i; fin_cases i <;> simp
      map_add' := by intro x y; ext i; fin_cases i <;> simp; ring
      map_smul' := by intro t x; ext i; fin_cases i <;> simp }
  map_vadd' := by intro x y; ext i; fin_cases i <;> simp [blueSwapHomeomorph, blueSwap]; ring

theorem plane_triangle_span (v : Fin 3 → Diagram.Plane) (hv : AffineIndependent ℝ v) :
    affineSpan ℝ (range v) = ⊤ := by
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨v 0, subset_affineSpan ℝ _ (mem_range_self 0)⟩).mp
  rw [direction_affineSpan]
  apply hv.vectorSpan_eq_top_of_card_eq_finrank_add_one
  simp [Module.finrank_prod]

theorem affine_red_hull (R : Fin 3 → Space) (E : Space ≃ᵃ[ℝ] Space)
    (r : Fin 3 → Diagram.Plane) (hR : ∀ i, R i = E (redPoint (r i))) :
    convexHull ℝ (range R) = E '' (redLinear '' convexHull ℝ (range r)) := by
  symm
  calc
    E '' (redLinear '' convexHull ℝ (range r)) =
        E '' convexHull ℝ (redLinear '' range r) := by rw [redLinear.image_convexHull]
    _ = convexHull ℝ (E '' (redLinear '' range r)) := E.toAffineMap.image_convexHull _
    _ = convexHull ℝ (range R) := by
      congr 1
      rw [image_image, ← range_comp]
      exact congrArg range (funext hR).symm

theorem affine_blue_hull (B : Fin 3 → Space) (E : Space ≃ᵃ[ℝ] Space)
    (b : Fin 3 → Diagram.Plane) (hB : ∀ i, B i = E (blueSwap (redPoint (b i)))) :
    convexHull ℝ (range B) = E '' (blueAffine '' (redLinear '' convexHull ℝ (range b))) := by
  symm
  calc
    E '' (blueAffine '' (redLinear '' convexHull ℝ (range b))) =
        E '' (blueAffine '' convexHull ℝ (redLinear '' range b)) := by rw [redLinear.image_convexHull]
    _ = E '' convexHull ℝ (blueAffine '' (redLinear '' range b)) :=
      congrArg (fun S : Set Space => E '' S) (blueAffine.toAffineMap.image_convexHull _)
    _ = convexHull ℝ (E '' (blueAffine '' (redLinear '' range b))) := E.toAffineMap.image_convexHull _
    _ = convexHull ℝ (range B) := by
      congr 1
      rw [image_image, image_image, ← range_comp]
      exact congrArg range (funext hB).symm

/-- Recognition after an explicit affine frame has been constructed. The
inputs are the original triangles, not abstract proxy boundaries. -/
theorem hopf_of_triangle_frame (R B : Fin 3 → Space)
    (E : Space ≃ᵃ[ℝ] Space) (r b : Fin 3 → Diagram.Plane)
    (hr : AffineIndependent ℝ r) (hb : AffineIndependent ℝ b)
    (hR : ∀ i, R i = E (redPoint (r i)))
    (hB : ∀ i, B i = E (blueSwap (redPoint (b i))))
    (hr0 : (0 : Diagram.Plane) ∈ intrinsicInterior ℝ (convexHull ℝ (range r)))
    (hb0 : (0 : Diagram.Plane) ∈ intrinsicInterior ℝ (convexHull ℝ (range b)))
    (hre : positiveAxis ∈ intrinsicFrontier ℝ (convexHull ℝ (range r)))
    (hbe : positiveAxis ∈ intrinsicFrontier ℝ (convexHull ℝ (range b)))
    (hbside : ∀ i, (b i).1 ≤ 1) :
    AmbientIsotopic
      (intrinsicFrontier ℝ (convexHull ℝ (range R)) ∪
       intrinsicFrontier ℝ (convexHull ℝ (range B))) standardHopf := by
  let K := convexHull ℝ (range r)
  let L := convexHull ℝ (range b)
  have hKs : affineSpan ℝ K = ⊤ := by rw [affineSpan_convexHull]; exact plane_triangle_span r hr
  have hLs : affineSpan ℝ L = ⊤ := by rw [affineSpan_convexHull]; exact plane_triangle_span b hb
  have hKi := intrinsicInterior_eq_interior_of_span_top K hKs
  have hLi := intrinsicInterior_eq_interior_of_span_top L hLs
  have hKf := intrinsicFrontier_eq_frontier_of_span_top K hKs
  have hLf := intrinsicFrontier_eq_frontier_of_span_top L hLs
  have hKc : IsCompact K := (finite_range r).isCompact_convexHull (𝕜 := ℝ)
  have hLc : IsCompact L := (finite_range b).isCompact_convexHull (𝕜 := ℝ)
  have hside : ∀ p ∈ L, p.1 ≤ 1 := by
    change convexHull ℝ (range b) ⊆ {p : Diagram.Plane | p.1 ≤ 1}
    apply convexHull_min
    · rintro x ⟨i,rfl⟩; exact hbside i
    · exact convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear 1
  have h := hopf_of_affine_convex_disks E K L hKc hLc
    (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    (mem_interior_iff_mem_nhds.mp (hKi ▸ hr0))
    (mem_interior_iff_mem_nhds.mp (hLi ▸ hb0)) (hKf ▸ hre) (hLf ▸ hbe) hside
  have redHull := affine_red_hull R E r hR
  have blueHull := affine_blue_hull B E b hB
  rw [redHull, blueHull, E.intrinsicFrontier_image, E.intrinsicFrontier_image,
    blueAffine.intrinsicFrontier_image, intrinsicFrontier_linear_image redLinear redLinear_injective,
    intrinsicFrontier_linear_image redLinear redLinear_injective, hKf, hLf, ← Set.image_union]
  exact h

def threeFrameLinear (X Y Z : Space) : Space →ₗ[ℝ] Space where
  toFun := fun x => x 0 • X + x 1 • Y + x 2 • Z
  map_add' := by intro x y; simp [PiLp.add_apply, add_smul]; module
  map_smul' := by intro t x; simp [PiLp.smul_apply, smul_add, smul_smul]

theorem threeFrameLinear_injective (X Y Z : Space) (h : det3 X Y Z ≠ 0) :
    Function.Injective (threeFrameLinear X Y Z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h0 := congrArg (fun v => det3 v Y Z) hx
  have h1 := congrArg (fun v => det3 X v Z) hx
  have h2 := congrArg (fun v => det3 X Y v) hx
  have e0 : det3 (threeFrameLinear X Y Z x) Y Z = x 0 * det3 X Y Z := by
    simp [threeFrameLinear, det3, PiLp.add_apply, PiLp.smul_apply]; ring
  have e1 : det3 X (threeFrameLinear X Y Z x) Z = x 1 * det3 X Y Z := by
    simp [threeFrameLinear, det3, PiLp.add_apply, PiLp.smul_apply]; ring
  have e2 : det3 X Y (threeFrameLinear X Y Z x) = x 2 * det3 X Y Z := by
    simp [threeFrameLinear, det3, PiLp.add_apply, PiLp.smul_apply]; ring
  rw [e0, det3_zero_left] at h0
  rw [e1, show det3 X 0 Z = 0 by simp [det3]] at h1
  rw [e2, det3_zero_right] at h2
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right h
  · exact (mul_eq_zero.mp h1).resolve_right h
  · exact (mul_eq_zero.mp h2).resolve_right h

def threeFrame (O X Y Z : Space) (h : det3 X Y Z ≠ 0) : Space ≃ᵃ[ℝ] Space :=
  (LinearEquiv.ofInjectiveEndo (threeFrameLinear X Y Z)
    (threeFrameLinear_injective X Y Z h)).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ O)

theorem threeFrame_apply (O X Y Z : Space) (h : det3 X Y Z ≠ 0) (x : Space) :
    threeFrame O X Y Z h x = x 0 • X + x 1 • Y + x 2 • Z + O := rfl

def supportingTriangle (t α β γ : ℝ) : Fin 3 → Diagram.Plane :=
  ![(1,-t),(1,1-t),(-(α+β)/γ,(α*t-β*(1-t))/γ)]

theorem supporting_triangle_frame
    (a b c d z q p r : Space) (t s α β γ A B C : ℝ)
    (hg : γ ≠ 0) (hC : C ≠ 0)
    (hsum : α+β+γ=1) (hSum : A+B+C=1)
    (hp : p = (1-t) • a + t • b) (hr : r = (1-s) • c + s • d)
    (hrR : r = α • a + β • b + γ • z)
    (hpB : p = A • c + B • d + C • q)
    (hD : det3 (b-a) (d-c) (z-a) ≠ 0) :
    ∃ E : Space ≃ᵃ[ℝ] Space,
      E (redPoint 0) = r ∧ E (redPoint positiveAxis) = p ∧
      E (blueSwap (redPoint 0)) = p ∧ E (blueSwap (redPoint positiveAxis)) = r ∧
      (∀ i, (![a,b,z] : Fin 3 → Space) i = E (redPoint (supportingTriangle t α β γ i))) ∧
      (∀ i, (![c,d,q] : Fin 3 → Space) i =
        E (blueSwap (redPoint (supportingTriangle s A B C i)))) := by
  have hpr : p-r = (t-β) • (b-a) - γ • (z-a) := by
    rw [hp,hrR]
    have ha : α = 1-β-γ := by linarith
    rw [ha]; module
  have hd : det3 (p-r) (b-a) (d-c) ≠ 0 := by
    have he : det3 (p-r) (b-a) (d-c) = -γ * det3 (b-a) (d-c) (z-a) := by
      rw [hpr]
      simp [det3, PiLp.sub_apply, PiLp.smul_apply]; ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr hg) hD
  let E := threeFrame r (p-r) (b-a) (d-c) hd
  have e (x : Space) : E x = x 0 • (p-r) + x 1 • (b-a) + x 2 • (d-c) + r := rfl
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simp [redPoint, Diagram.liftPoint]
  · rw [e]; simp [redPoint, Diagram.liftPoint, positiveAxis]
  · rw [e]; simp [redPoint, Diagram.liftPoint, blueSwap]
  · rw [e]; simp [redPoint, Diagram.liftPoint, blueSwap, positiveAxis]
  · intro i
    fin_cases i
    · rw [e, hp]; simp [supportingTriangle, redPoint, Diagram.liftPoint]; module
    · rw [e, hp]; simp [supportingTriangle, redPoint, Diagram.liftPoint]; module
    · rw [e]
      simp only [supportingTriangle, Matrix.cons_val_two, redPoint, Diagram.liftPoint]
      rw [hp, hrR]
      ext j
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
      field_simp
      have hh : α = 1-β-γ := by linarith
      rw [hh]; ring
  · intro i
    fin_cases i
    · rw [e, hr]; simp [supportingTriangle, redPoint, Diagram.liftPoint, blueSwap]; module
    · rw [e, hr]; simp [supportingTriangle, redPoint, Diagram.liftPoint, blueSwap]; module
    · rw [e]
      simp only [supportingTriangle, Matrix.cons_val_two, redPoint, Diagram.liftPoint, blueSwap]
      rw [hr, hpB]
      ext j
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
      field_simp
      have hh : A = 1-B-C := by linarith
      rw [hh]; ring

theorem hopf_of_frame_piercings (R B : Fin 3 → Space)
    (hRind : AffineIndependent ℝ R) (hBind : AffineIndependent ℝ B)
    (E : Space ≃ᵃ[ℝ] Space) (r b : Fin 3 → Diagram.Plane)
    (hR : ∀ i, R i = E (redPoint (r i)))
    (hB : ∀ i, B i = E (blueSwap (redPoint (b i))))
    (O P : Space)
    (hrO : E (redPoint 0) = O) (hrP : E (redPoint positiveAxis) = P)
    (hbP : E (blueSwap (redPoint 0)) = P)
    (hbO : E (blueSwap (redPoint positiveAxis)) = O)
    (hOri : O ∈ intrinsicInterior ℝ (convexHull ℝ (range R)))
    (hPrf : P ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)))
    (hPbi : P ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hObf : O ∈ intrinsicFrontier ℝ (convexHull ℝ (range B)))
    (hside : ∀ i, (b i).1 ≤ 1) :
    AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range R)) ∪
      intrinsicFrontier ℝ (convexHull ℝ (range B))) standardHopf := by
  have hr : AffineIndependent ℝ r := by
    apply AffineIndependent.of_comp (E.toAffineMap.comp redLinear.toAffineMap)
    convert hRind using 1
    exact (funext hR).symm
  have hb : AffineIndependent ℝ b := by
    apply AffineIndependent.of_comp
      (E.toAffineMap.comp (blueAffine.toAffineMap.comp redLinear.toAffineMap))
    convert hBind using 1
    exact (funext hB).symm
  have redMem (S : Set Diagram.Plane) (x : Diagram.Plane) :
      E (redPoint x) ∈ E '' (redLinear '' S) ↔ x ∈ S := by
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
      exact redLinear_injective (E.injective he) ▸ hy
    · intro hx; exact mem_image_of_mem E (mem_image_of_mem redLinear hx)
  have blueMem (S : Set Diagram.Plane) (x : Diagram.Plane) :
      E (blueSwap (redPoint x)) ∈ E '' (blueAffine '' (redLinear '' S)) ↔ x ∈ S := by
    constructor
    · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,he⟩
      exact redLinear_injective (blueAffine.injective (E.injective he)) ▸ hy
    · intro hx
      exact mem_image_of_mem E (mem_image_of_mem blueAffine (mem_image_of_mem redLinear hx))
  rw [affine_red_hull R E r hR, E.intrinsicInterior_image,
    intrinsicInterior_linear_image redLinear redLinear_injective, ← hrO] at hOri
  rw [affine_red_hull R E r hR, E.intrinsicFrontier_image,
    intrinsicFrontier_linear_image redLinear redLinear_injective, ← hrP] at hPrf
  rw [affine_blue_hull B E b hB, E.intrinsicInterior_image, blueAffine.intrinsicInterior_image,
    intrinsicInterior_linear_image redLinear redLinear_injective, ← hbP] at hPbi
  rw [affine_blue_hull B E b hB, E.intrinsicFrontier_image, blueAffine.intrinsicFrontier_image,
    intrinsicFrontier_linear_image redLinear redLinear_injective, ← hbO] at hObf
  exact hopf_of_triangle_frame R B E r b hr hb hR hB
    ((redMem _ _).mp hOri) ((blueMem _ _).mp hPbi)
    ((redMem _ _).mp hPrf) ((blueMem _ _).mp hObf) hside

/-- Two mutual strict base/interior piercings with transverse planes give an
ambient isotopy of the actual triangle boundaries to the standard Hopf union. -/
theorem hopf_of_transverse_base_piercings (a b c d z q p r : Space)
    (hpR : inOpenBase a b p) (hpB : inPositiveTriangle c d q p)
    (hrB : inOpenBase c d r) (hrR : inPositiveTriangle a b z r)
    (hD : det3 (b-a) (d-c) (z-a) ≠ 0)
    (hDB : det3 (b-a) (d-c) (q-c) ≠ 0) :
    AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range ![a,b,z])) ∪
      intrinsicFrontier ℝ (convexHull ℝ (range ![c,d,q]))) standardHopf := by
  have hRi := triangle_independent_of_det a b z (d-c) hD
  have hBi := triangle_independent_of_det c d q (b-a)
    (by rw [det3_swap_left]; exact neg_ne_zero.mpr hDB)
  have hpf := openBase_intrinsicFrontier hRi hpR
  have hrf := openBase_intrinsicFrontier hBi hrB
  have hpi := positiveTriangle_intrinsicInterior hpB
  have hri := positiveTriangle_intrinsicInterior hrR
  obtain ⟨t,ht0,ht1,hpt⟩ := hpR
  obtain ⟨s,hs0,hs1,hrs⟩ := hrB
  obtain ⟨α,β,γ,hα,hβ,hγ,hsum,hr⟩ := hrR
  obtain ⟨A,B,C,hA,hB,hC,hSum,hp⟩ := hpB
  obtain ⟨E,he0,he1,hb0,hb1,heR,heB⟩ := supporting_triangle_frame
    a b c d z q p r t s α β γ A B C hγ.ne' hC.ne' hsum hSum hpt hrs hr hp hD
  apply hopf_of_frame_piercings ![a,b,z] ![c,d,q] hRi hBi E
    (supportingTriangle t α β γ) (supportingTriangle s A B C) heR heB r p
    he0 he1 hb0 hb1 hri hpf hpi hrf
  intro i
  fin_cases i <;> simp [supportingTriangle]
  exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hC.le).trans (by norm_num)

/-- The manuscript's strict determinant certificate recognizes an actual
Hopf link, including nondegeneracy and the ambient isotopy conclusion. -/
theorem crossing_certificate_hopf (a b c d z q : Space)
    (h : CrossingCertificate a b c d z q) :
    AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range ![a,b,z])) ∪
      intrinsicFrontier ℝ (convexHull ℝ (range ![c,d,q]))) standardHopf := by
  have hDR : det3 (b-a) (d-c) (z-a) ≠ 0 := by
    intro hz; have hx := h.2.1; rw [hz, mul_zero] at hx; exact (lt_irrefl 0) hx
  have hDB : det3 (b-a) (d-c) (q-c) ≠ 0 := by
    intro hz; have hx := h.1; rw [hz, mul_zero] at hx; exact (lt_irrefl 0) hx
  obtain ⟨p,r,hpR,hpB,hrB,hrR⟩ := crossing_certificate_piercings a b c d z q h
  exact hopf_of_transverse_base_piercings a b c d z q p r hpR hpB hrB hrR hDR hDB

end
end Trefoil.Hopf


/- Source module: HopfEndpointPerturbation -/

namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

/-- The signed factors for moving the four base endpoints. -/
def endpointFactor (lam mu : ℝ) : Fin 4 → ℝ := ![1-lam,lam,-(1-mu),-mu]

theorem endpoint_determinant (a b c d e : Space) (lam mu : ℝ)
    (heq : a + lam • (b-a) = c + mu • (d-c)) :
    det3 (b-e) (d-c) (e-c) = (1-lam)*det3 (b-a) (d-c) (e-a) ∧
    det3 (e-a) (d-c) (a-c) = lam*det3 (b-a) (d-c) (e-a) ∧
    det3 (b-a) (d-e) (a-e) = -(1-mu)*det3 (b-a) (d-c) (e-a) ∧
    det3 (b-a) (e-c) (a-c) = -mu*det3 (b-a) (d-c) (e-a) := by
  have hac : a-c = -lam • (b-a) + mu • (d-c) := by
    calc
      a-c = (a+lam • (b-a)) - c - lam • (b-a) := by module
      _ = _ := by rw [heq]; module
  have hbe : b-e = (b-a)-(e-a) := by module
  have hec : e-c = (e-a)+(a-c) := by module
  have hde : d-e = (d-c)-(a-c)-(e-a) := by module
  have hae : a-e = -(e-a) := by module
  rw [hbe, hec, hde, hae, hac]
  simp [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem update_endpoint_determinant (p : Fin 6 → Space) (i : Fin 4) (e : Space)
    (lam mu : ℝ) (heq : p 0 + lam • (p 1-p 0) = p 2 + mu • (p 3-p 2)) :
    let v := Function.update p i.castSucc.castSucc e
    det3 (v 1-v 0) (v 3-v 2) (v 0-v 2) =
      endpointFactor lam mu i * det3 (p 1-p 0) (p 3-p 2) (e-p 0) := by
  obtain ⟨h0,h1,h2,h3⟩ := endpoint_determinant (p 0) (p 1) (p 2) (p 3) e lam mu heq
  fin_cases i
  · simpa [Function.update, endpointFactor] using h0
  · simpa [Function.update, endpointFactor] using h1
  · simpa [Function.update, endpointFactor] using h2
  · simpa [Function.update, endpointFactor] using h3

/-- Endpoint perturbation on the original source set. The closure hypothesis
specifies the side selected in manuscript Lemma 7. The conclusion is an
ambient Hopf isotopy, not merely a determinant sign. -/
theorem original_endpoint_perturbation (p : Fin 6 → Space) (i : Fin 4) (S : Set Space)
    (lam mu : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hm0 : 0 < mu) (hm1 : mu < 1)
    (heq : p 0 + lam • (p 1-p 0) = p 2 + mu • (p 3-p 2))
    (hop : det3 (p 1-p 0) (p 3-p 2) (p 5-p 2) *
      det3 (p 1-p 0) (p 3-p 2) (p 4-p 0) < 0)
    (hclosure : p i.castSucc.castSucc ∈ closure
      {e | e ∈ S ∧ endpointFactor lam mu i * det3 (p 1-p 0) (p 3-p 2) (e-p 0) *
        det3 (p 1-p 0) (p 3-p 2) (p 4-p 0) < 0}) :
    ∃ e ∈ S, let v := Function.update p i.castSucc.castSucc e
      CrossingCertificate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) ∧
      AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range ![v 0,v 1,v 4])) ∪
        intrinsicFrontier ℝ (convexHull ℝ (range ![v 2,v 3,v 5]))) standardHopf := by
  let j : Fin 6 := i.castSucc.castSucc
  let F : Space → (Fin 6 → Space) := fun e => Function.update p j e
  have hF : Continuous F := by
    apply continuous_pi
    intro k
    by_cases hk : k=j
    · subst k
      simp only [F, Function.update_self]
      fun_prop
    · simpa [F, Function.update_of_ne hk] using (continuous_const : Continuous (fun _ : Space => p k))
  have hFp : F (p j) = p := Function.update_eq_self j p
  let DR (v : Fin 6 → Space) := det3 (v 1-v 0) (v 3-v 2) (v 4-v 0)
  have hc : Continuous DR := by dsimp [DR, det3]; fun_prop
  have hdr : DR p ≠ 0 := by intro hz; change _ * DR p < 0 at hop; rw [hz,mul_zero] at hop; exact (lt_irrefl 0) hop
  have hstable : ∀ᶠ e in 𝓝 (p j), CrossingCore ((F e) 0) ((F e) 1) ((F e) 2)
      ((F e) 3) ((F e) 4) ((F e) 5) := by
    have hmem := crossing_core_open.mem_nhds
      (crossing_core_at_planar_crossing _ _ _ _ _ _ lam mu hl0 hl1 hm0 hm1 heq hop)
    have hmem' : {v | CrossingCore (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)} ∈ 𝓝 (F (p j)) := by
      rwa [hFp]
    exact hF.continuousAt hmem' 
  have hsign : ∀ᶠ e in 𝓝 (p j), 0 < DR (F e) * DR p := by
    apply ((hc.comp hF).mul continuous_const).continuousAt.eventually
    apply isOpen_Ioi.mem_nhds
    change 0 < DR (F (p j)) * DR p
    rw [hFp]
    exact mul_self_pos.mpr hdr
  obtain ⟨e,heStable,heS,heSign⟩ :=
    (mem_closure_iff_nhds.mp hclosure) _ (hstable.and hsign)
  have hdelta := update_endpoint_determinant p i e lam mu heq
  have hs : det3 ((F e) 1-(F e) 0) ((F e) 3-(F e) 2) ((F e) 0-(F e) 2) * DR (F e) < 0 := by
    change det3 ((F e) 1-(F e) 0) ((F e) 3-(F e) 2) ((F e) 0-(F e) 2) = _ at hdelta
    rw [hdelta]
    rcases mul_pos_iff.mp heStable.2 with h | h <;>
      rcases mul_neg_iff.mp heSign with k | k
    · exact False.elim (not_lt_of_ge h.2.le k.2)
    · exact mul_neg_of_neg_of_pos k.1 h.1
    · exact mul_neg_of_pos_of_neg k.1 h.1
    · exact False.elim (not_lt_of_ge k.2.le h.2)
  have cert := crossing_core_certificate _ _ _ _ _ _ heStable.1 hs
  exact ⟨e,heS,cert,crossing_certificate_hopf _ _ _ _ _ _ cert⟩

theorem proper_crossing_hopf_neighborhood (p : Fin 6 → Space) (lam mu : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (heq : p 0 + lam • (p 1-p 0) = p 2 + mu • (p 3-p 2))
    (hopposite : det3 (p 1-p 0) (p 3-p 2) (p 5-p 2) *
      det3 (p 1-p 0) (p 3-p 2) (p 4-p 0) < 0) :
    ∃ U : Set (Fin 6 → Space), IsOpen U ∧ p ∈ U ∧
      ∀ v ∈ U, det3 (v 1-v 0) (v 3-v 2) (v 0-v 2) *
        det3 (v 1-v 0) (v 3-v 2) (v 4-v 0) < 0 →
        AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range ![v 0,v 1,v 4])) ∪
          intrinsicFrontier ℝ (convexHull ℝ (range ![v 2,v 3,v 5]))) standardHopf := by
  refine ⟨{v | CrossingCore (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)},
    crossing_core_open, crossing_core_at_planar_crossing _ _ _ _ _ _ lam mu
      hlam0 hlam1 hmu0 hmu1 heq hopposite, ?_⟩
  intro v hv hs
  exact crossing_certificate_hopf _ _ _ _ _ _ (crossing_core_certificate _ _ _ _ _ _ hv hs)

end
end Trefoil.Hopf


/- Source module: HopfMutualPiercing -/
namespace Trefoil.Hopf
open Set Topology
noncomputable section

def inClosedBase (a b p : Space) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1-t) • a + t • b

theorem closedBase_intrinsicFrontier {a b c p : Space}
    (h : AffineIndependent ℝ ![a,b,c]) (hp : inClosedBase a b p) :
    p ∈ intrinsicFrontier ℝ (convexHull ℝ (range ![a,b,c])) := by
  obtain ⟨C⟩ := barycentricChart_exists ![a,b,c] h
  obtain ⟨t, ht, ht1, rfl⟩ := hp
  have he : (1-t) • a + t • b = a + t • (b-a) := by module
  rw [he]
  have hm : a+t • (b-a) ∈ convexHull ℝ (range ![a,b,c]) := by
    rw [← he]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
      (by linarith) ht (by ring)
  apply (C.frontier_iff (convexHull_subset_affineSpan (𝕜 := ℝ) _ hm)).mpr
  have hcoord : C.coord (a+t • (b-a)) = ![1-t,t,0] := C.coord_edge ![a,b,c] t
  rw [hcoord]
  exact ⟨by intro i; fin_cases i <;> simp <;> linarith, 2, by simp⟩

theorem hopf_of_closed_base_piercings (a b c d z q p r : Space)
    (hpR : inClosedBase a b p) (hpB : inPositiveTriangle c d q p)
    (hrB : inClosedBase c d r) (hrR : inPositiveTriangle a b z r)
    (hD : det3 (b-a) (d-c) (z-a) ≠ 0)
    (hDB : det3 (b-a) (d-c) (q-c) ≠ 0) :
    AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range ![a,b,z])) ∪
      intrinsicFrontier ℝ (convexHull ℝ (range ![c,d,q]))) standardHopf := by
  have hRi := triangle_independent_of_det a b z (d-c) hD
  have hBi := triangle_independent_of_det c d q (b-a)
    (by rw [det3_swap_left]; exact neg_ne_zero.mpr hDB)
  have hpf := closedBase_intrinsicFrontier hRi hpR
  have hrf := closedBase_intrinsicFrontier hBi hrB
  have hpi := positiveTriangle_intrinsicInterior hpB
  have hri := positiveTriangle_intrinsicInterior hrR
  obtain ⟨t,ht0,ht1,hpt⟩ := hpR
  obtain ⟨s,hs0,hs1,hrs⟩ := hrB
  obtain ⟨α,β,γ,hα,hβ,hγ,hsum,hr⟩ := hrR
  obtain ⟨A,B,C,hA,hB,hC,hSum,hp⟩ := hpB
  obtain ⟨E,he0,he1,hb0,hb1,heR,heB⟩ := supporting_triangle_frame
    a b c d z q p r t s α β γ A B C hγ.ne' hC.ne' hsum hSum hpt hrs hr hp hD
  apply hopf_of_frame_piercings ![a,b,z] ![c,d,q] hRi hBi E
    (supportingTriangle t α β γ) (supportingTriangle s A B C) heR heB r p
    he0 he1 hb0 hb1 hri hpf hpi hrf
  intro i
  fin_cases i <;> simp [supportingTriangle]
  exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hC.le).trans (by norm_num)

theorem triangle_not_collinear (a b z : Space) (h : AffineIndependent ℝ ![a,b,z]) :
    ∀ t : ℝ, z ≠ (1-t) • a + t • b := by
  intro t hz
  have hs : ∑ i : Fin 3, (![1-t,t,0] : Fin 3 → ℝ) i =
      ∑ i : Fin 3, (![0,0,1] : Fin 3 → ℝ) i := by simp [Fin.sum_univ_three]
  have hp : ∑ i : Fin 3, (![1-t,t,0] : Fin 3 → ℝ) i • (![a,b,z] : Fin 3 → Space) i =
      ∑ i : Fin 3, (![0,0,1] : Fin 3 → ℝ) i • (![a,b,z] : Fin 3 → Space) i := by
    simpa [Fin.sum_univ_three] using hz.symm
  have hh := h.eq_of_sum_eq_sum hs hp (2 : Fin 3) (Finset.mem_univ _)
  norm_num at hh

theorem triangle_has_transverse_vector (a b z : Space) (h : AffineIndependent ℝ ![a,b,z]) :
    ∃ n : Space, det3 (b-a) n (z-a) ≠ 0 := by
  by_contra! hn
  let r := b-a
  let w := z-a
  have h0 := hn !₂[1,0,0]
  have h1 := hn !₂[0,1,0]
  have h2 := hn !₂[0,0,1]
  change det3 r !₂[1,0,0] w = 0 at h0
  change det3 r !₂[0,1,0] w = 0 at h1
  change det3 r !₂[0,0,1] w = 0 at h2
  have cross (i j : Fin 3) : r i * w j - r j * w i = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [det3] <;> linarith
  have hne : r ≠ 0 := by
    intro hr
    have hab : b=a := sub_eq_zero.mp hr
    have hh := h.injective (show (![a,b,z] : Fin 3 → Space) 1 = (![a,b,z] : Fin 3 → Space) 0 from hab)
    norm_num at hh
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! hall
    exact hne (by ext i; exact hall i)
  have hw : w = (w i / r i) • r := by
    ext j
    change w j = w i / r i * r j
    field_simp [hi]
    nlinarith [cross i j]
  apply triangle_not_collinear a b z h (w i / r i)
  have he : z-a = (w i / r i) • (b-a) := hw
  calc
    z = a+(z-a) := by module
    _ = _ := by rw [he]; module

def triangleHeight (a b z : Space) : Space →ᵃ[ℝ] ℝ where
  toFun := fun x => det3 (b-a) (z-a) (x-a)
  linear :=
    { toFun := fun x => det3 (b-a) (z-a) x
      map_add' := by intro x y; exact det3_add_right _ _ _ _
      map_smul' := by intro t x; exact det3_smul_right _ _ _ _ }
  map_vadd' := by
    intro p v
    change det3 (b-a) (z-a) (v+p-a) = det3 (b-a) (z-a) v + det3 (b-a) (z-a) (p-a)
    rw [show v+p-a=v+(p-a) by module, det3_add_right]

theorem triangle_height_zero (a b z x : Space)
    (hx : x ∈ affineSpan ℝ (range ![a,b,z])) : triangleHeight a b z x = 0 := by
  have hle : affineSpan ℝ (range ![a,b,z]) ≤
      (affineSpan ℝ ({0} : Set ℝ)).comap (triangleHeight a b z) := by
    apply affineSpan_le.mpr
    rintro y ⟨i,rfl⟩
    change triangleHeight a b z (![a,b,z] i) ∈ affineSpan ℝ ({0} : Set ℝ)
    rw [AffineSubspace.mem_affineSpan_singleton]
    fin_cases i <;> simp [triangleHeight, det3] <;> ring
  have hh := hle hx
  simpa [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton] using hh

theorem mem_triangle_plane_of_height_zero (a b z x : Space)
    (hind : AffineIndependent ℝ ![a,b,z]) (hx : triangleHeight a b z x = 0) :
    x ∈ affineSpan ℝ (range ![a,b,z]) := by
  obtain ⟨n,hn⟩ := triangle_has_transverse_vector a b z hind
  let D := det3 (b-a) n (z-a)
  let t := det3 (x-a) n (z-a) / D
  let u := det3 (b-a) n (x-a) / D
  have hid := crossing_cramer a b x (x+n) (z-a)
  have hzero : det3 (b-a) (x-a) (z-a) = 0 := by
    have he : det3 (b-a) (x-a) (z-a) = -triangleHeight a b z x := by
      simp [triangleHeight,det3]; ring
    rw [he,hx,neg_zero]
  have hneg : det3 (b-a) n (a-x) = -det3 (b-a) n (x-a) := by
    simp [det3,PiLp.sub_apply]; ring
  have hid' : a+t • (b-a) = x-u • (z-a) := by
    have hh := congrArg (fun v : Space => D⁻¹ • v) hid
    dsimp [D] at hh
    simp only [add_sub_cancel_left, hzero, neg_zero, zero_smul, add_zero, hneg,
      smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
    simpa only [t,u,D,div_eq_inv_mul,mul_neg,neg_smul,← sub_eq_add_neg] using hh
  have hp : ∑ i : Fin 3, (![1-t-u,t,u] : Fin 3 → ℝ) i • (![a,b,z] : Fin 3 → Space) i = x := by
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    calc
      (1-t-u) • a+t • b+u • z = (a+t • (b-a))+u • (z-a) := by module
      _ = x := by rw [hid']; module
  have hs : ∑ i : Fin 3, (![1-t-u,t,u] : Fin 3 → ℝ) i = 1 := by simp [Fin.sum_univ_three]; ring
  have hm := affineCombination_mem_affineSpan (s := Finset.univ) hs (![a,b,z] : Fin 3 → Space)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs, hp] at hm
  exact hm

/-- Distinct triangle planes force a transverse supporting-edge frame. -/
theorem transverse_of_mutual_plane_points (a b c d z q p r : Space)
    (hR : AffineIndependent ℝ ![a,b,z]) (hB : AffineIndependent ℝ ![c,d,q])
    (hne : affineSpan ℝ (range ![a,b,z]) ≠ affineSpan ℝ (range ![c,d,q]))
    (hp : p ∈ affineSpan ℝ (range ![a,b,z]))
    (hr : r ∈ affineSpan ℝ (range ![a,b,z]))
    (hrB : inClosedBase c d r) (hpB : inPositiveTriangle c d q p) :
    det3 (b-a) (d-c) (z-a) ≠ 0 := by
  intro hd
  let f := triangleHeight a b z
  have hlin : f.linear (d-c) = 0 := by
    change det3 (b-a) (z-a) (d-c) = 0
    have he : det3 (b-a) (z-a) (d-c) = -det3 (b-a) (d-c) (z-a) := by simp [det3]; ring
    rw [he,hd,neg_zero]
  have hcd : f d = f c := by
    have hh := f.linear_apply_vsub d c
    change f.linear (d-c) = f d-f c at hh
    rw [hlin] at hh
    linarith
  have hfr : f r=0 := triangle_height_zero a b z r hr
  have hfp : f p=0 := triangle_height_zero a b z p hp
  obtain ⟨s,_,_,hrs⟩ := hrB
  have hfc : f c=0 := by
    have hh := f.apply_lineMap c d s
    simp only [AffineMap.lineMap_apply_module] at hh
    rw [← hrs, hfr, hcd] at hh
    change 0 = (1-s)*f c+s*f c at hh
    nlinarith
  have hfd : f d=0 := hcd.trans hfc
  obtain ⟨A,B,C,hA,hBpos,hC,hSum,hpB⟩ := hpB
  have hsum : ∑ i : Fin 3, (![A,B,C] : Fin 3 → ℝ) i = 1 := by simpa [Fin.sum_univ_three] using hSum
  have hh := affine_apply_weighted_sum Finset.univ (![A,B,C] : Fin 3 → ℝ) ![c,d,q] f hsum
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hh
  change f (A • c+B • d+C • q) = A*f c+B*f d+C*f q at hh
  rw [← hpB,hfp,hfc,hfd,mul_zero,mul_zero,zero_add,zero_add] at hh
  have hfq : f q=0 := (mul_eq_zero.mp hh.symm).resolve_left hC.ne'
  have hle : affineSpan ℝ (range ![c,d,q]) ≤ affineSpan ℝ (range ![a,b,z]) := by
    apply affineSpan_le.mpr
    rintro x ⟨i,rfl⟩
    apply mem_triangle_plane_of_height_zero a b z _ hR
    fin_cases i <;> assumption
  apply hne
  symm
  apply hB.affineSpan_eq_of_le_of_card_eq_finrank_add_one hle
  rw [direction_affineSpan,hR.finrank_vectorSpan (by simp : Fintype.card (Fin 3)=2+1)]
  simp

theorem positiveTriangle_of_intrinsicInterior (v : Fin 3 → Space)
    (hv : AffineIndependent ℝ v) {p : Space}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (range v))) :
    inPositiveTriangle (v 0) (v 1) (v 2) p := by
  obtain ⟨C⟩ := barycentricChart_exists v hv
  have hspan := convexHull_subset_affineSpan (𝕜 := ℝ) (range v) (intrinsicInterior_subset hp)
  have hpos := (C.positive_iff_intrinsicInterior hspan).mpr hp
  obtain ⟨hs,hh⟩ := C.reconstruct p hspan
  refine ⟨C.coord p 0,C.coord p 1,C.coord p 2,hpos 0,hpos 1,hpos 2,?_,?_⟩
  · simpa [Fin.sum_univ_three] using hs
  · simpa [Fin.sum_univ_three] using hh.symm

theorem triangle_boundary_closed_edge (v : Fin 3 → Space) (C : BarycentricChart v) {y : Space}
    (hy : y ∈ intrinsicFrontier ℝ (convexHull ℝ (range v))) :
    inClosedBase (v 1) (v 2) y ∨ inClosedBase (v 0) (v 2) y ∨ inClosedBase (v 0) (v 1) y := by
  have hclosed := ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hyHull := intrinsicFrontier_subset hclosed hy
  have hySpan := convexHull_subset_affineSpan (𝕜 := ℝ) (range v) hyHull
  obtain ⟨hn, k, hk⟩ := (C.frontier_iff hySpan).mp hy
  obtain ⟨hs,hp⟩ := C.reconstruct y hySpan
  simp only [Fin.sum_univ_three] at hs hp
  fin_cases k
  · left
    change C.coord y 0 = 0 at hk
    refine ⟨C.coord y 2,hn 2,?_,?_⟩
    · linarith [hn 1]
    · calc
        y = C.coord y 1 • v 1 + C.coord y 2 • v 2 := by simpa [hk] using hp.symm
        _ = _ := by rw [show C.coord y 1 = 1-C.coord y 2 by linarith]
  · right; left
    change C.coord y 1 = 0 at hk
    refine ⟨C.coord y 2,hn 2,?_,?_⟩
    · linarith [hn 0]
    · calc
        y = C.coord y 0 • v 0 + C.coord y 2 • v 2 := by simpa [hk] using hp.symm
        _ = _ := by rw [show C.coord y 0 = 1-C.coord y 2 by linarith]
  · right; right
    change C.coord y 2 = 0 at hk
    refine ⟨C.coord y 1,hn 1,?_,?_⟩
    · linarith [hn 0]
    · calc
        y = C.coord y 0 • v 0 + C.coord y 1 • v 1 := by simpa [hk] using hp.symm
        _ = _ := by rw [show C.coord y 0 = 1-C.coord y 1 by linarith]

theorem reindex_boundary_base (v : Fin 3 → Space) (hv : AffineIndependent ℝ v)
    {p : Space} (hp : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range v))) :
    ∃ e : Fin 3 ≃ Fin 3, inClosedBase (v (e 0)) (v (e 1)) p := by
  obtain ⟨C⟩ := barycentricChart_exists v hv
  rcases triangle_boundary_closed_edge v C hp with h | h | h
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), by simpa [Equiv.swap_apply_def] using h⟩
  · exact ⟨Equiv.swap 1 2, by simpa [Equiv.swap_apply_def] using h⟩
  · exact ⟨Equiv.refl _,h⟩

/-- Manuscript Lemma 3 in full: arbitrary nondegenerate triangles in distinct
planes, with mutual boundary/interior piercings, are the ambient Hopf link.
Piercing at a triangle vertex is included. -/
theorem mutual_piercings_hopf (R B : Fin 3 → Space)
    (hR : AffineIndependent ℝ R) (hB : AffineIndependent ℝ B)
    (hplanes : affineSpan ℝ (range R) ≠ affineSpan ℝ (range B))
    (p r : Space)
    (hpR : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)))
    (hpB : p ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hrB : r ∈ intrinsicFrontier ℝ (convexHull ℝ (range B)))
    (hrR : r ∈ intrinsicInterior ℝ (convexHull ℝ (range R))) :
    AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range R)) ∪
      intrinsicFrontier ℝ (convexHull ℝ (range B))) standardHopf := by
  obtain ⟨e,he⟩ := reindex_boundary_base R hR hpR
  obtain ⟨f,hf⟩ := reindex_boundary_base B hB hrB
  let R' : Fin 3 → Space := ![R (e 0),R (e 1),R (e 2)]
  let B' : Fin 3 → Space := ![B (f 0),B (f 1),B (f 2)]
  have er : R' = R ∘ e := by ext i; fin_cases i <;> rfl
  have eb : B' = B ∘ f := by ext i; fin_cases i <;> rfl
  have rangeR : range R' = range R := by rw [er]; exact e.surjective.range_comp R
  have rangeB : range B' = range B := by rw [eb]; exact f.surjective.range_comp B
  have hiR : AffineIndependent ℝ R' := er ▸ hR.comp_embedding e.toEmbedding
  have hiB : AffineIndependent ℝ B' := eb ▸ hB.comp_embedding f.toEmbedding
  have hinR : r ∈ intrinsicInterior ℝ (convexHull ℝ (range R')) := by rwa [rangeR]
  have hinB : p ∈ intrinsicInterior ℝ (convexHull ℝ (range B')) := by rwa [rangeB]
  have hbdR : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range R')) := by rwa [rangeR]
  have hbdB : r ∈ intrinsicFrontier ℝ (convexHull ℝ (range B')) := by rwa [rangeB]
  have hposR := positiveTriangle_of_intrinsicInterior R' hiR hinR
  have hposB := positiveTriangle_of_intrinsicInterior B' hiB hinB
  have hne : affineSpan ℝ (range R') ≠ affineSpan ℝ (range B') := by rwa [rangeR,rangeB]
  have spanIn {v : Fin 3 → Space} {x : Space}
      (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range v))) :
      x ∈ affineSpan ℝ (range v) := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hx)
  have spanBd {v : Fin 3 → Space} {x : Space}
      (hx : x ∈ intrinsicFrontier ℝ (convexHull ℝ (range v))) :
      x ∈ affineSpan ℝ (range v) := convexHull_subset_affineSpan (𝕜 := ℝ) _
        (intrinsicFrontier_subset ((finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed hx)
  have hD := transverse_of_mutual_plane_points (R' 0) (R' 1) (B' 0) (B' 1) (R' 2) (B' 2) p r
    hiR hiB hne (spanBd hbdR) (spanIn hinR) hf hposB
  have hD' := transverse_of_mutual_plane_points (B' 0) (B' 1) (R' 0) (R' 1) (B' 2) (R' 2) r p
    hiB hiR (Ne.symm hne) (spanBd hbdB) (spanIn hinB) he hposR
  have hDB : det3 (R' 1-R' 0) (B' 1-B' 0) (B' 2-B' 0) ≠ 0 := by
    rw [det3_swap_left] at hD'
    exact neg_ne_zero.mp hD'
  have result := hopf_of_closed_base_piercings (R' 0) (R' 1) (B' 0) (B' 1) (R' 2) (B' 2) p r
    he hposB hf hposR hD hDB
  change AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range R')) ∪
    intrinsicFrontier ℝ (convexHull ℝ (range B'))) standardHopf at result
  simpa only [rangeR,rangeB] using result

/-- Manuscript Lemma 4, including its ambient-isotopy conclusion. -/
theorem section_produces_hopf (R B : Fin 3 → Space)
    (hR : AffineIndependent ℝ R) (hB : AffineIndependent ℝ B)
    (hplanes : affineSpan ℝ (range R) ≠ affineSpan ℝ (range B)) {p q : Space}
    (hpR : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)))
    (hpB : p ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hqSpan : q ∈ affineSpan ℝ (range B)) (hqB : q ∉ convexHull ℝ (range B))
    (hsection : openSegment ℝ p q ⊆ intrinsicInterior ℝ (convexHull ℝ (range R))) :
    AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range R)) ∪
      intrinsicFrontier ℝ (convexHull ℝ (range B))) standardHopf := by
  obtain ⟨r,hr,hp⟩ := section_produces_mutual_piercings R B hB hpR hpB hqSpan hqB hsection
  exact mutual_piercings_hopf R B hR hB hplanes p r hp.1 hp.2 hr.1 hr.2

end
end Trefoil.Hopf


/- Source module: HopfPlanarLimit -/

namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem reverse_pair_with_approximants {S T : Set Space}
    (hS : IsCompact S) (hT : IsCompact T) (hne : S.Nonempty)
    (apart : Disjoint S T) (nonsep : ¬SphereSeparated S T)
    (o u : Space) (hu : u ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ c : ℝ, 0 < c ∧ y - x = c • u ∧
      ∃ X Y : ℕ → Space, ∃ η ν : ℕ → ℝ,
        (∀ n, X n ∈ S ∧ Y n ∈ T ∧ 0 < η n ∧
          Y n-X n = η n • (o-X n+ν n • u)) ∧
        Tendsto X atTop (𝓝 x) ∧ Tendsto Y atTop (𝓝 y) := by
  classical
  have hits (n : ℕ) := radial_hit_from_center hS hT.isClosed hne apart nonsep
    (o + ((n : ℝ) + 1) • u)
  choose x hx y hy t ht0 ht1 heq using hits
  let v (n : ℕ) := u + (1 / ((n : ℝ) + 1)) • (o - x n)
  have hray (n : ℕ) : SameRay ℝ (v n) (y n - x n) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hc : 0 < (1 - t n) * ((n : ℝ) + 1) := mul_pos (by linarith [ht1 n]) hn
    have hid : ((1 - t n) * ((n : ℝ) + 1)) • v n = y n - x n := by
      dsimp [v]
      rw [smul_add, smul_smul]
      have hcancel : ((1 - t n) * ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) = 1 - t n := by
        field_simp
      rw [hcancel, heq n]
      module
    rw [← hid]
    exact SameRay.sameRay_pos_smul_right _ hc
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (hS.prod hT).tendsto_subseq
    (x := fun n => (x n, y n)) (fun n => ⟨hx n, hy n⟩)
  have hxlim : Tendsto (fun n => x (φ n)) atTop (𝓝 z.1) := by
    simpa only [Function.comp_def] using (continuous_fst.tendsto z).comp hlim
  have hylim : Tendsto (fun n => y (φ n)) atTop (𝓝 z.2) := by
    simpa only [Function.comp_def] using (continuous_snd.tendsto z).comp hlim
  have hinv : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hvlim : Tendsto (fun n => v (φ n)) atTop (𝓝 u) := by
    simpa only [v, zero_smul, add_zero] using
      (tendsto_const_nhds (x := u)).add
        (hinv.smul ((tendsto_const_nhds (x := o)).sub hxlim))
  have hdiff : z.2 - z.1 ≠ 0 := by
    intro h
    exact Set.disjoint_left.mp apart hz.1 (sub_eq_zero.mp h ▸ hz.2)
  have hfinal : SameRay ℝ u (z.2 - z.1) :=
    sameRay_of_tendsto hvlim (hylim.sub hxlim) (Eventually.of_forall fun n => hray (φ n))
  obtain ⟨c, hc, he⟩ := hfinal.exists_pos_left hu hdiff
  refine ⟨z.1,hz.1,z.2,hz.2,c,hc,he.symm,
    (fun n => x (φ n)),(fun n => y (φ n)),(fun n => 1-t (φ n)),
    (fun n => (φ n : ℝ)+1),?_,hxlim,hylim⟩
  intro n
  refine ⟨hx _,hy _,by linarith [ht1 (φ n)],?_⟩
  dsimp only
  rw [heq]
  module


theorem reverse_approximation_determinant (a c o u x y : Space) (A η ν : ℝ)
    (hac : a-c = A • u) (hxy : y-x = η • (o-x+ν • u)) :
    det3 (x-a) (y-c) (a-c) = -η*A*det3 (x-a) u (o-c) := by
  have hy : y-c = (1-η) • (x-a) + ((1-η)*A+η*ν) • u + η • (o-c) := by
    calc
      y-c = (y-x)+(x-a)+(a-c) := by module
      _ = η • (o-x+ν • u)+(x-a)+A • u := by rw [hxy,hac]
      _ = _ := by
        have ho : o-x = (o-c)-(x-a)-A • u := by rw [← hac]; module
        rw [ho]; module
  rw [hy,hac]
  simp [det3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
  ring

/-- The limiting reverse-pair construction supplies a strict certificate at
an actual approximating pair. No rate of convergence or nonzero limiting
interpolation weight is assumed. -/
theorem hopf_from_reverse_approximants
    (a c o u x y z q : Space) (A l : ℝ) (hA : 0 < A) (hl : 0 < l)
    (hac : a-c = A • u) (hyx : y-x = l • u)
    (X Y : ℕ → Space) (η ν : ℕ → ℝ)
    (hxy : ∀ n, 0 < η n ∧ Y n-X n = η n • (o-X n+ν n • u))
    (hxlim : Tendsto X atTop (𝓝 x)) (hylim : Tendsto Y atTop (𝓝 y))
    (hz : 0 < det3 (x-a) u (o-a) * det3 (x-a) u (z-a))
    (hq : det3 (x-a) u (o-a) * det3 (x-a) u (q-a) < 0) :
    ∃ n : ℕ, CrossingCertificate a (X n) c (Y n) z q ∧
      AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range ![a,X n,z])) ∪
        intrinsicFrontier ℝ (convexHull ℝ (range ![c,Y n,q]))) standardHopf := by
  let F (v : Space) := det3 (x-a) u (v-a)
  have hAl : 0 < A+l := add_pos hA hl
  have hs : y-c = (x-a)+(A+l) • u := by
    calc
      y-c = (y-x)+(x-a)+(a-c) := by module
      _ = _ := by rw [hac,hyx]; module
  have hshift (v : Space) : v-c = (v-a)+A • u := by rw [← hac]; module
  have hdet (v : Space) : det3 (x-a) (y-c) (v-a) = (A+l)*F v := by
    rw [hs]
    simp [det3,F,PiLp.add_apply,PiLp.smul_apply]; ring
  have hdetB : det3 (x-a) (y-c) (q-c) = (A+l)*F q := by
    rw [hs,hshift]
    simp [det3,F,PiLp.add_apply,PiLp.smul_apply]; ring
  have hFo : det3 (x-a) u (o-c) = F o := by
    rw [hshift]
    simp [det3,F,PiLp.add_apply,PiLp.smul_apply]; ring
  have hFzq : F q * F z < 0 := by
    change 0 < F o * F z at hz
    change F o * F q < 0 at hq
    rcases mul_pos_iff.mp hz with h | h <;> rcases mul_neg_iff.mp hq with k | k
    · exact mul_neg_of_neg_of_pos k.2 h.2
    · linarith [h.1,k.1]
    · linarith [h.1,k.1]
    · exact mul_neg_of_pos_of_neg k.2 h.2
  have hop : det3 (x-a) (y-c) (q-c) * det3 (x-a) (y-c) (z-a) < 0 := by
    rw [hdetB,hdet]
    have hh := mul_neg_of_pos_of_neg (mul_pos hAl hAl) hFzq
    nlinarith only [hh]
  let lam := A/(A+l)
  have hl0 : 0 < lam := div_pos hA hAl
  have hl1 : lam < 1 := (div_lt_one hAl).mpr (by linarith)
  have heq : a+lam • (x-a) = c+lam • (y-c) := by
    rw [hs,smul_add,smul_smul]
    have he : lam*(A+l)=A := div_mul_cancel₀ A hAl.ne'
    rw [he,← hac]
    module
  let V (n : ℕ) : Fin 6 → Space := ![a,X n,c,Y n,z,q]
  let W : Fin 6 → Space := ![a,x,c,y,z,q]
  have hlim : Tendsto V atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · exact hxlim
    · exact tendsto_const_nhds
    · exact hylim
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hcore : CrossingCore a x c y z q :=
    crossing_core_at_planar_crossing a x c y z q lam lam hl0 hl1 hl0 hl1 heq hop
  have hev : ∀ᶠ n in atTop, CrossingCore a (X n) c (Y n) z q :=
    hlim (crossing_core_open.mem_nhds hcore)
  let G (n : ℕ) := det3 (X n-a) u (o-c) * det3 (X n-a) (Y n-c) (z-a)
  have hG : Tendsto G atTop (𝓝 ((A+l)*(F o*F z))) := by
    have cf : Continuous (fun p : Space × Space => det3 (p.1-a) u (o-c) * det3 (p.1-a) (p.2-c) (z-a)) := by
      dsimp [det3]; fun_prop
    have hh := cf.continuousAt.tendsto.comp (hxlim.prodMk_nhds hylim)
    change Tendsto G atTop (𝓝 (det3 (x-a) u (o-c)*det3 (x-a) (y-c) (z-a))) at hh
    rw [hFo,hdet] at hh
    have he : F o * ((A+l)*F z) = (A+l)*(F o*F z) := by ring
    rwa [he] at hh
  have hGpos : ∀ᶠ n in atTop, 0 < G n :=
    hG (isOpen_Ioi.mem_nhds (mul_pos hAl hz))
  obtain ⟨n,hnCore,hnG⟩ := (hev.and hGpos).exists
  have hδ := reverse_approximation_determinant a c o u (X n) (Y n) A (η n) (ν n) hac (hxy n).2
  have hside : det3 (X n-a) (Y n-c) (a-c)*det3 (X n-a) (Y n-c) (z-a) < 0 := by
    rw [hδ]
    have hh := mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hxy n).1 hA)) hnG
    change -(η n*A) * (det3 (X n-a) u (o-c)*det3 (X n-a) (Y n-c) (z-a)) < 0 at hh
    nlinarith only [hh]
  have cert := crossing_core_certificate a (X n) c (Y n) z q hnCore hside
  exact ⟨n,cert,crossing_certificate_hopf _ _ _ _ _ _ cert⟩

end
end Trefoil.Hopf


/- Source module: HopfPlanarSelection -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

/-- Signed area in the horizontal coordinate plane. -/
def planarCross (u v : Space) : ℝ := u 0*v 1-u 1*v 0

def transverseLevel (u : Space) : Space →ₗ[ℝ] ℝ where
  toFun := planarCross u
  map_add' := by intro x y; simp [planarCross,PiLp.add_apply]; ring
  map_smul' := by intro t x; simp [planarCross,PiLp.smul_apply]; ring

def Straddles (S : Set Space) (f : Space → ℝ) : Prop :=
  (∃ p ∈ S, 0 < f p) ∧ ∃ q ∈ S, f q < 0

def PlanarStraddles (S : Set Space) (u a : Space) : Prop :=
  Straddles (S ∩ {v | v 2=0}) (fun v => planarCross u (v-a))

structure PlanarForwardWindow (S T : Set Space) where
  u : Space
  horizontal : u 2=0
  nonzero : u ≠ 0
  red : Fin 2 → Space
  blue : Fin 2 → Space
  red_mem : ∀ i, red i ∈ S
  blue_mem : ∀ i, blue i ∈ T
  red_horizontal : ∀ i, red i 2=0
  blue_horizontal : ∀ i, blue i 2=0
  forward : ∀ i, ∃ A : ℝ, 0 < A ∧ red i-blue i = A • u
  separate : planarCross u (red 1-red 0) ≠ 0
  red_straddles : ∀ i, PlanarStraddles S u (red i)
  blue_straddles : ∀ i, PlanarStraddles T u (red i)

/-- Equal transverse levels in a plane determine a positive displacement in
`u`, when a fixed linear coordinate certifies the forward gap. -/
theorem planar_positive_multiple (u v : Space) (hu : u ≠ 0)
    (hu2 : u 2=0) (hv2 : v 2=0) (hlevel : planarCross u v=0)
    (g : Space →ₗ[ℝ] ℝ) (hgu : 0 < g u) (hgv : 0 < g v) :
    ∃ A : ℝ, 0 < A ∧ v=A • u := by
  have repr : ∃ A : ℝ, v=A • u := by
    by_cases h0 : u 0=0
    · have h1 : u 1 ≠ 0 := by
        intro h1; apply hu; ext i; fin_cases i <;> simp_all
      have hv0 : v 0=0 := by
        simp [planarCross,h0] at hlevel
        exact hlevel.resolve_left h1
      refine ⟨v 1/u 1,?_⟩
      ext i; fin_cases i <;> simp [h0,hu2,hv0,hv2,h1]
    · refine ⟨v 0/u 0,?_⟩
      ext i; fin_cases i
      · simp [h0]
      · change v 1=v 0/u 0*u 1
        field_simp
        dsimp [planarCross] at hlevel
        nlinarith
      · simp [hu2,hv2]
  obtain ⟨A,hA⟩ := repr
  refine ⟨A,?_,hA⟩
  rw [hA,map_smul,smul_eq_mul] at hgv
  exact (mul_pos_iff.mp hgv).resolve_right (by rintro ⟨_,hn⟩; linarith)
    |>.1

theorem path_level_hit (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    {s : ℝ} (hs0 : min (f 0) (f 1) ≤ s) (hs1 : s ≤ max (f 0) (f 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t=s := by
  rcases le_total (f 0) (f 1) with h | h
  · exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc
      ⟨by simpa [min_eq_left h] using hs0,by simpa [max_eq_right h] using hs1⟩
  · exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc
      ⟨by simpa [min_eq_right h] using hs0,by simpa [max_eq_left h] using hs1⟩

/-- Two separated continuous planar source arcs whose transverse ranges overlap
produce two distinct forward source pairs, each straddled by both arcs. -/
theorem forward_window_of_planar_paths (S T : Set Space) (R B : ℝ → Space)
    (hR : ContinuousOn R (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hRS : ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ S) (hBT : ∀ t ∈ Icc (0 : ℝ) 1, B t ∈ T)
    (hR2 : ∀ t ∈ Icc (0 : ℝ) 1, R t 2=0) (hB2 : ∀ t ∈ Icc (0 : ℝ) 1, B t 2=0)
    (u : Space) (hu : u ≠ 0) (hu2 : u 2=0)
    (g : Space →ₗ[ℝ] ℝ) (hgu : 0 < g u)
    (hgap : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, 0 < g (R r-B b))
    (s : ℝ)
    (hRs : min (planarCross u (R 0)) (planarCross u (R 1)) < s ∧
      s < max (planarCross u (R 0)) (planarCross u (R 1)))
    (hBs : min (planarCross u (B 0)) (planarCross u (B 1)) < s ∧
      s < max (planarCross u (B 0)) (planarCross u (B 1))) :
    Nonempty (PlanarForwardWindow S T) := by
  let fR := fun t => planarCross u (R t)
  let fB := fun t => planarCross u (B t)
  have cfR : ContinuousOn fR (Icc 0 1) :=
    (transverseLevel u).continuous_of_finiteDimensional.comp_continuousOn hR
  have cfB : ContinuousOn fB (Icc 0 1) :=
    (transverseLevel u).continuous_of_finiteDimensional.comp_continuousOn hB
  let L := max (min (fR 0) (fR 1)) (min (fB 0) (fB 1))
  let U := min (max (fR 0) (fR 1)) (max (fB 0) (fB 1))
  have hLs : L<s := max_lt hRs.1 hBs.1
  have hsU : s<U := lt_min hRs.2 hBs.2
  have hLU : L<U := hLs.trans hsU
  let level : Fin 2 → ℝ := ![(2*L+U)/3,(L+2*U)/3]
  have bounds (i : Fin 2) : L<level i ∧ level i<U := by
    fin_cases i <;> dsimp [level] <;> constructor <;> linarith
  have redBounds (i : Fin 2) : min (fR 0) (fR 1)<level i ∧ level i<max (fR 0) (fR 1) :=
    ⟨lt_of_le_of_lt (le_max_left _ _) (bounds i).1,
      lt_of_lt_of_le (bounds i).2 (min_le_left _ _)⟩
  have blueBounds (i : Fin 2) : min (fB 0) (fB 1)<level i ∧ level i<max (fB 0) (fB 1) :=
    ⟨lt_of_le_of_lt (le_max_right _ _) (bounds i).1,
      lt_of_lt_of_le (bounds i).2 (min_le_right _ _)⟩
  have rHits (i : Fin 2) := path_level_hit fR cfR (redBounds i).1.le (redBounds i).2.le
  have bHits (i : Fin 2) := path_level_hit fB cfB (blueBounds i).1.le (blueBounds i).2.le
  choose rt hrt ert using rHits
  choose bt hbt ebt using bHits
  dsimp [fR] at ert
  dsimp [fB] at ebt
  have evalSub (v w : Space) : planarCross u (v-w)=planarCross u v-planarCross u w := by
    simp [planarCross,PiLp.sub_apply]; ring
  have straddle (P : ℝ → Space) (Q : Set Space)
      (hP : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Q)
      (hP2 : ∀ t ∈ Icc (0 : ℝ) 1, P t 2=0)
      (a : Space) (lo : min (planarCross u (P 0)) (planarCross u (P 1)) < planarCross u a)
      (hi : planarCross u a < max (planarCross u (P 0)) (planarCross u (P 1))) :
      PlanarStraddles Q u a := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    rcases le_total (planarCross u (P 0)) (planarCross u (P 1)) with h | h
    · rw [min_eq_left h] at lo
      rw [max_eq_right h] at hi
      exact ⟨⟨P 1,⟨hP 1 h1,hP2 1 h1⟩,by dsimp; rw [evalSub]; linarith⟩,
        P 0,⟨hP 0 h0,hP2 0 h0⟩,by dsimp; rw [evalSub]; linarith⟩
    · rw [min_eq_right h] at lo
      rw [max_eq_left h] at hi
      exact ⟨⟨P 0,⟨hP 0 h0,hP2 0 h0⟩,by dsimp; rw [evalSub]; linarith⟩,
        P 1,⟨hP 1 h1,hP2 1 h1⟩,by dsimp; rw [evalSub]; linarith⟩
  refine ⟨⟨u,hu2,hu,(fun i => R (rt i)),(fun i => B (bt i)),
    (fun i => hRS _ (hrt i)),(fun i => hBT _ (hbt i)),
    (fun i => hR2 _ (hrt i)),(fun i => hB2 _ (hbt i)),?_,?_,?_,?_⟩⟩
  · intro i
    apply planar_positive_multiple u (R (rt i)-B (bt i)) hu hu2
    · simp [PiLp.sub_apply,hR2 _ (hrt i),hB2 _ (hbt i)]
    · rw [evalSub,ert i,ebt i,sub_self]
    · exact hgu
    · exact hgap _ (hrt i) _ (hbt i)
  · rw [evalSub,ert 1,ert 0]
    dsimp [level]
    linarith
  · intro i
    apply straddle R S hRS hR2
    · rw [ert i]; exact (redBounds i).1
    · rw [ert i]; exact (redBounds i).2
  · intro i
    apply straddle B T hBT hB2
    · rw [ert i]; exact (blueBounds i).1
    · rw [ert i]; exact (blueBounds i).2

end
end Trefoil.Hopf


/- Source module: HopfPlanarWindow -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

/-- The vertices lie on the two specified source sets, and the actual triangle
boundaries, not an abstract combinatorial model, form an ambient Hopf link. -/
def InscribedHopfTriangles (S T : Set Space) : Prop :=
  ∃ R B : Fin 3 → Space, (∀ i, R i ∈ S) ∧ (∀ i, B i ∈ T) ∧
    AffineIndependent ℝ R ∧ AffineIndependent ℝ B ∧
    AmbientIsotopic (intrinsicFrontier ℝ (convexHull ℝ (range R)) ∪
      intrinsicFrontier ℝ (convexHull ℝ (range B))) standardHopf

theorem inscribed_hopf_of_certificate {S T : Set Space} (a b c d z q : Space)
    (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ S)
    (hc : c ∈ T) (hd : d ∈ T) (hq : q ∈ T)
    (h : CrossingCertificate a b c d z q) : InscribedHopfTriangles S T := by
  obtain ⟨hR,hB,_⟩ := crossing_certificate_geometric a b c d z q h
  refine ⟨![a,b,z],![c,d,q],?_,?_,hR,hB,crossing_certificate_hopf _ _ _ _ _ _ h⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- A nonzero scalar preserves the existence of both strict signs. -/
theorem straddles_mul {S : Set Space} {f : Space → ℝ} (h : Straddles S f)
    (k : ℝ) (hk : k ≠ 0) : Straddles S (fun v => k*f v) := by
  obtain ⟨⟨p,hp,hp0⟩,q,hq,hq0⟩ := h
  rcases lt_or_gt_of_ne hk with hk | hk
  · exact ⟨⟨q,hq,mul_pos_of_neg_of_neg hk hq0⟩,p,hp,mul_neg_of_neg_of_pos hk hp0⟩
  · exact ⟨⟨p,hp,mul_pos hk hp0⟩,q,hq,mul_neg_of_pos_of_neg hk hq0⟩

theorem horizontal_determinant (a u x v : Space)
    (ha : a 2=0) (hu : u 2=0) (hx : x 2=0) :
    det3 (x-a) u (v-a) = planarCross (x-a) u * v 2 := by
  simp [det3,planarCross,PiLp.sub_apply,ha,hu,hx]; ring

theorem planar_argument_determinant (a u x v : Space)
    (ha : a 2=0) (hu : u 2=0) (hv : v 2=0) :
    det3 (x-a) u (v-a) = x 2 * planarCross u (v-a) := by
  simp [det3,planarCross,PiLp.sub_apply,ha,hu,hv]

/-- The two distinct forward lines cannot both give zero determinants at a
point above the reverse pair. -/
theorem forward_window_nonzero {S T : Set Space} (W : PlanarForwardWindow S T)
    (x o : Space) (hox : x 2 < o 2) :
    ∃ i : Fin 2, det3 (x-W.red i) W.u (o-W.red i) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hid : det3 (x-W.red 1) W.u (o-W.red 1) -
      det3 (x-W.red 0) W.u (o-W.red 0) =
      planarCross W.u (W.red 1-W.red 0) * (o 2-x 2) := by
    simp [det3,planarCross,PiLp.sub_apply,W.horizontal,W.red_horizontal]
    ring
  rw [hn 1,hn 0,sub_self] at hid
  have hh := mul_ne_zero W.separate (sub_pos.mpr hox).ne'
  exact hh hid.symm

/-- Whichever side of the plane contains the limiting reverse pair, the source
sets themselves supply both signs of the determinant used for perturbation. -/
theorem forward_window_determinant_straddles {S T : Set Space}
    (W : PlanarForwardWindow S T) (hS : Straddles S (fun v => v 2))
    (hT : Straddles T (fun v => v 2)) (x o : Space) (i : Fin 2)
    (hn : det3 (x-W.red i) W.u (o-W.red i) ≠ 0) :
    Straddles S (fun v => det3 (x-W.red i) W.u (v-W.red i)) ∧
    Straddles T (fun v => det3 (x-W.red i) W.u (v-W.red i)) := by
  by_cases hx : x 2=0
  · have hk : planarCross (x-W.red i) W.u ≠ 0 := by
      rw [horizontal_determinant _ _ _ _ (W.red_horizontal i) W.horizontal hx] at hn
      exact (mul_ne_zero_iff.mp hn).1
    have eq (v : Space) := horizontal_determinant (W.red i) W.u x v
      (W.red_horizontal i) W.horizontal hx
    constructor
    · simpa only [eq] using straddles_mul hS _ hk
    · simpa only [eq] using straddles_mul hT _ hk
  · have transfer (Q : Set Space) (hQ : PlanarStraddles Q W.u (W.red i)) :
        Straddles Q (fun v => det3 (x-W.red i) W.u (v-W.red i)) := by
      obtain ⟨⟨p,hp,hp0⟩,q,hq,hq0⟩ := straddles_mul hQ (x 2) hx
      refine ⟨⟨p,hp.1,?_⟩,q,hq.1,?_⟩
      · dsimp only
        rw [planar_argument_determinant _ _ _ _ (W.red_horizontal i) W.horizontal hp.2]
        exact hp0
      · dsimp only
        rw [planar_argument_determinant _ _ _ _ (W.red_horizontal i) W.horizontal hq.2]
        exact hq0
    exact ⟨transfer S (W.red_straddles i),transfer T (W.blue_straddles i)⟩

/-- Completion of the planar-forward-window branch: compactness, nonsplitting,
and actual source straddling produce six source vertices and an ambient Hopf
link. No determinant signs or limiting-pair witnesses are assumed. -/
theorem hopf_from_planar_forward_window {S T : Set Space}
    (hS : IsCompact S) (hT : IsCompact T) (apart : Disjoint S T)
    (nonsep : ¬SphereSeparated S T) (W : PlanarForwardWindow S T)
    (hSh : Straddles S (fun v => v 2)) (hTh : Straddles T (fun v => v 2)) :
    InscribedHopfTriangles S T := by
  have hne : S.Nonempty := ⟨W.red 0,W.red_mem 0⟩
  have cc : Continuous (fun v : Space => v 2) := by fun_prop
  obtain ⟨m,hm,hmax⟩ := hS.exists_isMaxOn hne cc.continuousOn
  let o : Space := !₂[0,0,m 2+1]
  obtain ⟨x,hx,y,hy,l,hl,hyx,X,Y,η,ν,hseq,hX,hY⟩ :=
    reverse_pair_with_approximants hS hT hne apart nonsep o W.u W.nonzero
  have hox : x 2 < o 2 := by
    change x 2 < m 2+1
    have hh : x 2 ≤ m 2 := hmax hx
    linarith
  obtain ⟨i,hi⟩ := forward_window_nonzero W x o hox
  obtain ⟨hred,hblue⟩ := forward_window_determinant_straddles W hSh hTh x o i hi
  let F (v : Space) := det3 (x-W.red i) W.u (v-W.red i)
  have signs : ∃ z ∈ S, ∃ q ∈ T, 0 < F o*F z ∧ F o*F q < 0 := by
    obtain ⟨⟨rp,hrp,hrp0⟩,rn,hrn,hrn0⟩ := hred
    obtain ⟨⟨bp,hbp,hbp0⟩,bn,hbn,hbn0⟩ := hblue
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact ⟨rn,hrn,bp,hbp,mul_pos_of_neg_of_neg hn hrn0,mul_neg_of_neg_of_pos hn hbp0⟩
    · exact ⟨rp,hrp,bn,hbn,mul_pos hp hrp0,mul_neg_of_pos_of_neg hp hbn0⟩
  obtain ⟨z,hz,q,hq,hz0,hq0⟩ := signs
  obtain ⟨A,hA,hac⟩ := W.forward i
  obtain ⟨n,hcert,_⟩ := hopf_from_reverse_approximants (W.red i) (W.blue i) o W.u x y z q
    A l hA hl hac hyx X Y η ν (fun n => ⟨(hseq n).2.2.1,(hseq n).2.2.2⟩) hX hY hz0 hq0
  exact inscribed_hopf_of_certificate _ _ _ _ _ _ (W.red_mem i) (hseq n).1 hz
    (W.blue_mem i) (hseq n).2.1 hq hcert

end
end Trefoil.Hopf


/- Source module: HopfEndpointSelection -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem straddles_choose_opposite {S T : Set Space} {f : Space → ℝ}
    (hS : Straddles S f) (hT : Straddles T f) (k : ℝ) (hk : k ≠ 0) :
    ∃ z ∈ S, ∃ q ∈ T, 0 < k*f z ∧ f q*f z < 0 := by
  obtain ⟨⟨sp,hsp,hsp0⟩,sn,hsn,hsn0⟩ := hS
  obtain ⟨⟨tp,htp,htp0⟩,tn,htn,htn0⟩ := hT
  rcases lt_or_gt_of_ne hk with hn | hp
  · exact ⟨sn,hsn,tp,htp,mul_pos_of_neg_of_neg hn hsn0,mul_neg_of_pos_of_neg htp0 hsn0⟩
  · exact ⟨sp,hsp,tn,htn,mul_pos hp hsp0,mul_neg_of_neg_of_pos htn0 hsp0⟩

/-- Off-plane accumulation supplies an appropriate one-sided accumulation and
third vertices of opposite signs on the two original sources. -/
theorem source_signs_from_offplane_closure {S T Q : Set Space} {f : Space → ℝ}
    (hS : Straddles S f) (hT : Straddles T f) (k : ℝ) (hk : k ≠ 0)
    (e : Space) (he : e ∈ closure {v | v ∈ Q ∧ f v ≠ 0}) :
    ∃ z ∈ S, ∃ q ∈ T, f q*f z < 0 ∧
      e ∈ closure {v | v ∈ Q ∧ k*f v*f z < 0} := by
  have eq : {v | v ∈ Q ∧ f v ≠ 0} =
      {v | v ∈ Q ∧ 0 < f v} ∪ {v | v ∈ Q ∧ f v < 0} := by
    ext v; simp only [mem_ofPred_eq,mem_union]
    constructor
    · rintro ⟨hv,hne⟩
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact Or.inr ⟨hv,hn⟩
      · exact Or.inl ⟨hv,hp⟩
    · rintro (⟨hv,hp⟩ | ⟨hv,hn⟩)
      · exact ⟨hv,hp.ne'⟩
      · exact ⟨hv,hn.ne⟩
  rw [eq,closure_union] at he
  rcases he with hp | hn
  · obtain ⟨z,hz,q,hq,hz0,hopp⟩ := straddles_choose_opposite hS hT (-k) (neg_ne_zero.mpr hk)
    refine ⟨z,hz,q,hq,hopp,closure_mono ?_ hp⟩
    intro v hv
    refine ⟨hv.1,?_⟩
    have hnz : k*f z<0 := by nlinarith only [hz0]
    have hh := mul_neg_of_pos_of_neg hv.2 hnz
    nlinarith only [hh]
  · obtain ⟨z,hz,q,hq,hz0,hopp⟩ := straddles_choose_opposite hS hT k hk
    refine ⟨z,hz,q,hq,hopp,closure_mono ?_ hn⟩
    intro v hv
    refine ⟨hv.1,?_⟩
    have hh := mul_neg_of_neg_of_pos hv.2 hz0
    nlinarith only [hh]

def crossingSource (S T : Set Space) : Fin 6 → Set Space := ![S,S,T,T,S,T]

theorem endpoint_factor_ne_zero (lam mu : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hm0 : 0 < mu) (hm1 : mu < 1) (i : Fin 4) :
    endpointFactor lam mu i ≠ 0 := by
  fin_cases i <;> simp [endpointFactor] <;> linarith

/-- The entire off-plane-accumulation branch of the straddled-crossing lemma.
Third vertices and the replacement endpoint are all selected from their own
source sets, including when the moving endpoint is blue. -/
theorem hopf_from_straddled_crossing_offplane {S T : Set Space}
    (a b c d : Space) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ T) (hd : d ∈ T)
    (lam mu : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hm0 : 0 < mu) (hm1 : mu < 1)
    (heq : a+lam • (b-a)=c+mu • (d-c))
    (hS : Straddles S (fun v => det3 (b-a) (d-c) (v-a)))
    (hT : Straddles T (fun v => det3 (b-a) (d-c) (v-a)))
    (i : Fin 4)
    (hclosure : ![a,b,c,d] i ∈ closure {v | v ∈ crossingSource S T i.castSucc.castSucc ∧
      det3 (b-a) (d-c) (v-a) ≠ 0}) : InscribedHopfTriangles S T := by
  let f (v : Space) := det3 (b-a) (d-c) (v-a)
  obtain ⟨z,hz,q,hq,hop,hcl⟩ := source_signs_from_offplane_closure hS hT
    (endpointFactor lam mu i) (endpoint_factor_ne_zero lam mu hl0 hl1 hm0 hm1 i) _ hclosure
  let p : Fin 6 → Space := ![a,b,c,d,z,q]
  have hshift (v : Space) : det3 (b-a) (d-c) (v-c)=f v := by
    have hac : a-c=mu • (d-c)-lam • (b-a) := by
      calc
        a-c=(a+lam • (b-a)) - c - lam • (b-a) := by module
        _ = _ := by rw [heq]; module
    have hv : v-c=(v-a)+mu • (d-c)-lam • (b-a) := by
      calc
        v-c=(v-a)+(a-c) := by module
        _ = _ := by rw [hac]; module
    rw [hv]
    simp [f,det3,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply]
    ring
  have hop' : det3 (p 1-p 0) (p 3-p 2) (p 5-p 2)*
      det3 (p 1-p 0) (p 3-p 2) (p 4-p 0)<0 := by
    change det3 (b-a) (d-c) (q-c)*f z<0
    rw [hshift]
    exact hop
  have heq' : p 0+lam • (p 1-p 0)=p 2+mu • (p 3-p 2) := heq
  have idx : p i.castSucc.castSucc = ![a,b,c,d] i := by fin_cases i <;> rfl
  have hcl' : p i.castSucc.castSucc ∈ closure {v | v ∈ crossingSource S T i.castSucc.castSucc ∧
      endpointFactor lam mu i * det3 (p 1-p 0) (p 3-p 2) (v-p 0)*
        det3 (p 1-p 0) (p 3-p 2) (p 4-p 0)<0} := by
    rw [idx]
    exact hcl
  obtain ⟨e,he,hcert,_⟩ := original_endpoint_perturbation p i
    (crossingSource S T i.castSucc.castSucc) lam mu hl0 hl1 hm0 hm1 heq' hop' hcl'
  let v := Function.update p i.castSucc.castSucc e
  have hp (j : Fin 6) : p j ∈ crossingSource S T j := by
    fin_cases j <;> assumption
  have hv (j : Fin 6) : v j ∈ crossingSource S T j := by
    by_cases hj : j=i.castSucc.castSucc
    · subst j; simpa [v] using he
    · simpa [v,Function.update_of_ne hj] using hp j
  exact inscribed_hopf_of_certificate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    (hv 0) (hv 1) (hv 4) (hv 2) (hv 3) (hv 5) hcert


/-- The straddled-crossing problem reduces, without a genericity assumption,
to source neighborhoods of all four endpoints lying entirely in the plane. -/
theorem straddled_crossing_hopf_or_planar_neighborhoods {S T : Set Space}
    (a b c d : Space) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ T) (hd : d ∈ T)
    (lam mu : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hm0 : 0 < mu) (hm1 : mu < 1)
    (heq : a+lam • (b-a)=c+mu • (d-c))
    (hS : Straddles S (fun v => det3 (b-a) (d-c) (v-a)))
    (hT : Straddles T (fun v => det3 (b-a) (d-c) (v-a))) :
    InscribedHopfTriangles S T ∨ ∀ i : Fin 4, ∃ U : Set Space,
      IsOpen U ∧ ![a,b,c,d] i ∈ U ∧
      ∀ v ∈ crossingSource S T i.castSucc.castSucc, v ∈ U → det3 (b-a) (d-c) (v-a)=0 := by
  classical
  by_cases hh : ∃ i : Fin 4, ![a,b,c,d] i ∈ closure
      {v | v ∈ crossingSource S T i.castSucc.castSucc ∧ det3 (b-a) (d-c) (v-a)≠0}
  · obtain ⟨i,hi⟩ := hh
    exact Or.inl (hopf_from_straddled_crossing_offplane a b c d ha hb hc hd lam mu
      hl0 hl1 hm0 hm1 heq hS hT i hi)
  · right
    intro i
    let Q := {v | v ∈ crossingSource S T i.castSucc.castSucc ∧ det3 (b-a) (d-c) (v-a)≠0}
    refine ⟨(closure Q)ᶜ,isClosed_closure.isOpen_compl,?_,?_⟩
    · exact fun hi => hh ⟨i,hi⟩
    · intro v hv hU
      by_contra hn
      exact hU (subset_closure ⟨hv,hn⟩)

end
end Trefoil.Hopf


/- Source module: HopfPlanarChords -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem planarCross_sub_right (u v w : Space) :
    planarCross u (v-w)=planarCross u v-planarCross u w := by
  simp [planarCross,PiLp.sub_apply]; ring

theorem planarCross_chord (u a b : Space) (t : ℝ) :
    planarCross u ((1-t) • a+t • b)=(1-t)*planarCross u a+t*planarCross u b := by
  simp [planarCross,PiLp.add_apply,PiLp.smul_apply]; ring

theorem strict_between_convex_values (r s t : ℝ) (ht0 : 0<t) (ht1 : t<1) (hrs : r≠s) :
    min r s < (1-t)*r+t*s ∧ (1-t)*r+t*s < max r s := by
  rcases lt_or_gt_of_ne hrs with h | h
  · rw [min_eq_left h.le,max_eq_right h.le]
    constructor <;> nlinarith
  · rw [min_eq_right h.le,max_eq_left h.le]
    constructor <;> nlinarith

/-- Two choices suffice to avoid the unique zero of a nonconstant affine
function; this is the finite choice used for the two chord fractions. -/
theorem third_fraction_avoids_zero (b k : ℝ) (hk : k≠0) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ b+t*k≠0 := by
  by_cases h : b+(1/3 : ℝ)*k=0
  · refine ⟨2/3,by norm_num,by norm_num,?_⟩
    intro hz
    apply hk
    linarith
  · exact ⟨1/3,by norm_num,by norm_num,h⟩

/-- Choose interior points of the two chords so that their difference is
parallel to neither chord. Both nonparallel chords and distinct parallel
supporting lines are included. -/
theorem choose_transverse_chord_direction (a b c d : Space)
    (hgeom : planarCross (b-a) (d-c)≠0 ∨
      (planarCross (a-c) (b-a)≠0 ∧ planarCross (a-c) (d-c)≠0)) :
    ∃ α β : ℝ, 0<α ∧ α<1 ∧ 0<β ∧ β<1 ∧
      let u := ((1-α) • a+α • b)-((1-β) • c+β • d)
      planarCross u (b-a)≠0 ∧ planarCross u (d-c)≠0 := by
  have eR (α β : ℝ) :
      planarCross (((1-α) • a+α • b)-((1-β) • c+β • d)) (b-a) =
      planarCross (a-c) (b-a)+β*planarCross (b-a) (d-c) := by
    simp [planarCross,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply]; ring
  have eB (α β : ℝ) :
      planarCross (((1-α) • a+α • b)-((1-β) • c+β • d)) (d-c) =
      planarCross (a-c) (d-c)+α*planarCross (b-a) (d-c) := by
    simp [planarCross,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply]; ring
  by_cases h : planarCross (b-a) (d-c)=0
  · have hn := hgeom.resolve_left (not_not.mpr h)
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
    · simpa only [eR,h,mul_zero,add_zero] using hn.1
    · simpa only [eB,h,mul_zero,add_zero] using hn.2
  · obtain ⟨α,ha0,ha1,ha⟩ := third_fraction_avoids_zero (planarCross (a-c) (d-c)) _ h
    obtain ⟨β,hb0,hb1,hb⟩ := third_fraction_avoids_zero (planarCross (a-c) (b-a)) _ h
    exact ⟨α,β,ha0,ha1,hb0,hb1,by simpa only [eR] using hb,by simpa only [eB] using ha⟩

/-- The overlap and forward direction required by the intermediate-value
construction are derived from the endpoint chords themselves. -/
theorem forward_window_of_planar_arcs (S T : Set Space) (R B : ℝ → Space)
    (hR : ContinuousOn R (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hRS : ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ S) (hBT : ∀ t ∈ Icc (0 : ℝ) 1, B t ∈ T)
    (hR2 : ∀ t ∈ Icc (0 : ℝ) 1, R t 2=0) (hB2 : ∀ t ∈ Icc (0 : ℝ) 1, B t 2=0)
    (g : Space →ₗ[ℝ] ℝ)
    (hgap : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, 0<g (R r-B b))
    (hgeom : planarCross (R 1-R 0) (B 1-B 0)≠0 ∨
      (planarCross (R 0-B 0) (R 1-R 0)≠0 ∧ planarCross (R 0-B 0) (B 1-B 0)≠0)) :
    Nonempty (PlanarForwardWindow S T) := by
  obtain ⟨α,β,ha0,ha1,hb0,hb1,hr,hb⟩ :=
    choose_transverse_chord_direction (R 0) (R 1) (B 0) (B 1) hgeom
  let p := (1-α) • R 0+α • R 1
  let q := (1-β) • B 0+β • B 1
  let u := p-q
  change planarCross u (R 1-R 0)≠0 at hr
  change planarCross u (B 1-B 0)≠0 at hb
  have hu : u≠0 := by intro hz; apply hr; simp [hz,planarCross]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hu2 : u 2=0 := by
    simp [u,p,q,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,hR2 _ h0,hR2 _ h1,hB2 _ h0,hB2 _ h1]
  have hgu : 0<g u := by
    have h00 := hgap 0 h0 0 h0
    have h01 := hgap 0 h0 1 h1
    have h10 := hgap 1 h1 0 h0
    have h11 := hgap 1 h1 1 h1
    have he : g u = (1-α)*((1-β)*g (R 0-B 0)+β*g (R 0-B 1))+
        α*((1-β)*g (R 1-B 0)+β*g (R 1-B 1)) := by
      simp [u,p,q,map_sub,map_add,map_smul,smul_eq_mul]; ring
    rw [he]
    exact add_pos (mul_pos (by linarith) (add_pos (mul_pos (by linarith) h00) (mul_pos hb0 h01)))
      (mul_pos ha0 (add_pos (mul_pos (by linarith) h10) (mul_pos hb0 h11)))
  have he : planarCross u p=planarCross u q := by
    have hh : planarCross u (p-q)=0 := by simp [u,planarCross]; ring
    rw [planarCross_sub_right] at hh
    linarith
  have hRne : planarCross u (R 0)≠planarCross u (R 1) := by
    intro hz; apply hr; rw [planarCross_sub_right,hz,sub_self]
  have hBne : planarCross u (B 0)≠planarCross u (B 1) := by
    intro hz; apply hb; rw [planarCross_sub_right,hz,sub_self]
  apply forward_window_of_planar_paths S T R B hR hB hRS hBT hR2 hB2 u hu hu2 g hgu hgap
    (planarCross u p)
  · simpa only [p,planarCross_chord] using
      strict_between_convex_values (planarCross u (R 0)) (planarCross u (R 1)) α ha0 ha1 hRne
  · rw [he]
    simpa only [q,planarCross_chord] using
      strict_between_convex_values (planarCross u (B 0)) (planarCross u (B 1)) β hb0 hb1 hBne

/-- A complete source-arc criterion: a separated pair of planar arcs with
noncollinear endpoint chords, on compact nonsplit sources which straddle the
plane, yields inscribed Hopf triangles. -/
theorem hopf_from_planar_arcs {S T : Set Space}
    (hS : IsCompact S) (hT : IsCompact T) (apart : Disjoint S T)
    (nonsep : ¬SphereSeparated S T)
    (hSh : Straddles S (fun v => v 2)) (hTh : Straddles T (fun v => v 2))
    (R B : ℝ → Space)
    (hR : ContinuousOn R (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hRS : ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ S) (hBT : ∀ t ∈ Icc (0 : ℝ) 1, B t ∈ T)
    (hR2 : ∀ t ∈ Icc (0 : ℝ) 1, R t 2=0) (hB2 : ∀ t ∈ Icc (0 : ℝ) 1, B t 2=0)
    (g : Space →ₗ[ℝ] ℝ)
    (hgap : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, 0<g (R r-B b))
    (hgeom : planarCross (R 1-R 0) (B 1-B 0)≠0 ∨
      (planarCross (R 0-B 0) (R 1-R 0)≠0 ∧ planarCross (R 0-B 0) (B 1-B 0)≠0)) :
    InscribedHopfTriangles S T := by
  obtain ⟨W⟩ := forward_window_of_planar_arcs S T R B hR hB hRS hBT hR2 hB2 g hgap hgeom
  exact hopf_from_planar_forward_window hS hT apart nonsep W hSh hTh

end
end Trefoil.Hopf


/- Source module: HopfRingLocalArc -/
namespace Trefoil.Hopf
open Set Filter Metric Topology
noncomputable section

/-- Every source point admits an injective compact parameter arc inside any
prescribed neighborhood. No smoothness, tameness, or local straightness is used. -/
theorem ContinuousRing.local_arc (K : ContinuousRing) (e : Space) (he : e ∈ K.carrier)
    (U : Set Space) (hU : U ∈ 𝓝 e) :
    ∃ R : ℝ → Space, Continuous R ∧ R 0=e ∧ InjOn R (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ K.carrier ∩ U := by
  obtain ⟨s,hs⟩ := he
  obtain ⟨t,ht⟩ : ∃ t : ℝ, (t : SourceCircle)=s := by
    induction s using QuotientAddGroup.induction_on with
    | _ r => exact ⟨r,rfl⟩
  let γ : ℝ → Space := fun r => K.curve (r : SourceCircle)
  have hγ : Continuous γ := K.embedded.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have heq : γ t=e := (congrArg K.curve ht).trans hs
  have hpull : {r | γ r ∈ U} ∈ 𝓝 t := (hγ.tendsto t) (by simpa only [heq] using hU)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hpull
  let ε : ℝ := min (δ/2) (1/2)
  have hε : 0<ε := lt_min (half_pos hδ) (by norm_num)
  have hεδ : ε<δ := (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε<1 := (min_le_right _ _).trans_lt (by norm_num)
  let R : ℝ → Space := fun r => γ (t+ε*r)
  have hR : Continuous R := hγ.comp (by fun_prop)
  have bounds (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : t+ε*r ∈ Ico t (t+1) := by
    constructor
    · nlinarith [hr.1]
    · nlinarith [hr.2]
  refine ⟨R,hR,by simpa [R] using heq,?_,?_⟩
  · intro x hx y hy hxy
    have source : ((t+ε*x : ℝ) : SourceCircle)=((t+ε*y : ℝ) : SourceCircle) :=
      K.embedded.injective hxy
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bounds x hx) (bounds y hy)).mp source
    nlinarith
  · intro r hr
    refine ⟨⟨((t+ε*r : ℝ) : SourceCircle),rfl⟩,hball ?_⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> nlinarith [hr.1,hr.2]

/-- In a plane, a nonzero vector cannot be collinear with two independent
vectors. This selects which blue endpoint can accompany a new red point. -/
theorem planar_common_zeros (r w v : Space) (hv : v 2=0)
    (hrw : planarCross r w≠0) (hrv : planarCross r v=0) (hwv : planarCross w v=0) :
    v=0 := by
  have e0 : planarCross r w * v 0 = w 0*planarCross r v-r 0*planarCross w v := by
    dsimp [planarCross]; ring
  have e1 : planarCross r w * v 1 = w 1*planarCross r v-r 1*planarCross w v := by
    dsimp [planarCross]; ring
  have v0 : v 0=0 := by rw [hrv,hwv,mul_zero,mul_zero,sub_self] at e0; exact (mul_eq_zero.mp e0).resolve_left hrw
  have v1 : v 1=0 := by rw [hrv,hwv,mul_zero,mul_zero,sub_self] at e1; exact (mul_eq_zero.mp e1).resolve_left hrw
  ext i; fin_cases i <;> simp [v0,v1,hv]

theorem planar_chords_geometry (a b c d : Space)
    (hc : c 2=0) (hd : d 2=0) (hcd : c≠d)
    (h : planarCross (a-c) (b-a)≠0) :
    planarCross (b-a) (d-c)≠0 ∨
      (planarCross (a-c) (b-a)≠0 ∧ planarCross (a-c) (d-c)≠0) := by
  by_cases hr : planarCross (b-a) (d-c)=0
  · right; refine ⟨h,?_⟩
    intro hw
    have hz := planar_common_zeros (a-c) (b-a) (d-c) (by simp [PiLp.sub_apply,hc,hd]) h hw hr
    exact hcd (sub_eq_zero.mp hz).symm
  · exact Or.inl hr

end
end Trefoil.Hopf


/- Source module: HopfPlanarNeighborhood -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem positive_gap_neighborhoods (a c : Space) (hne : a≠c) :
    ∃ g : Space →ₗ[ℝ] ℝ, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 c,
      ∀ r ∈ U, ∀ b ∈ V, 0<g (r-b) := by
  let g := (innerSL ℝ (a-c)).toLinearMap
  have hg : 0<g (a-c) := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  have cc : Continuous (fun p : Space × Space => g (p.1-p.2)) :=
    g.continuous_of_finiteDimensional.comp (continuous_fst.sub continuous_snd)
  have hn : {p : Space × Space | 0<g (p.1-p.2)} ∈ 𝓝 (a,c) :=
    (cc.tendsto (a,c)) (show Ioi (0 : ℝ) ∈ 𝓝 (g (a-c)) from isOpen_Ioi.mem_nhds hg)
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hn
  refine ⟨g,U,hU,V,hV,?_⟩
  intro r hr b hb
  exact @hsub (r,b) ⟨hr,hb⟩

/-- The planar-neighborhood branch for actual continuous rings in horizontal
coordinates. Three noncollinear source points and their planar neighborhoods
suffice; all arcs, chord choices, forward pairs, and third vertices are derived. -/
theorem hopf_from_three_planar_neighborhoods (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsep : ¬SphereSeparated A.carrier B.carrier)
    (hAh : Straddles A.carrier (fun v => v 2)) (hBh : Straddles B.carrier (fun v => v 2))
    (a c d : Space) (ha : a ∈ A.carrier) (hc : c ∈ B.carrier) (hd : d ∈ B.carrier)
    (ha2 : a 2=0) (hc2 : c 2=0) (hd2 : d 2=0)
    (hind : planarCross (c-a) (d-a)≠0)
    (hNa : ∃ U ∈ 𝓝 a, ∀ v ∈ A.carrier ∩ U, v 2=0)
    (hNc : ∃ U ∈ 𝓝 c, ∀ v ∈ B.carrier ∩ U, v 2=0)
    (hNd : ∃ U ∈ 𝓝 d, ∀ v ∈ B.carrier ∩ U, v 2=0) :
    InscribedHopfTriangles A.carrier B.carrier := by
  let C : Fin 2 → Space := ![c,d]
  have hC (i : Fin 2) : C i ∈ B.carrier := by fin_cases i <;> assumption
  have hC2 (i : Fin 2) : C i 2=0 := by fin_cases i <;> assumption
  have hNC (i : Fin 2) : ∃ U ∈ 𝓝 (C i), ∀ v ∈ B.carrier ∩ U, v 2=0 := by
    fin_cases i <;> assumption
  have hne (i : Fin 2) : a≠C i := by
    intro he
    exact Set.disjoint_left.mp apart ha (he ▸ hC i)
  have gaps (i : Fin 2) := positive_gap_neighborhoods a (C i) (hne i)
  choose g U hU V hV hgap using gaps
  obtain ⟨Ua,hUa,planeA⟩ := hNa
  obtain ⟨R,hR,hR0,hinjR,hmemR⟩ := A.local_arc a ha (Ua ∩ (U 0 ∩ U 1))
    (inter_mem hUa (inter_mem (hU 0) (hU 1)))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hR2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : R t 2=0 :=
    planeA _ ⟨(hmemR t ht).1,(hmemR t ht).2.1⟩
  have hRa : R 1≠a := by
    intro he
    have hh := hinjR h1 h0 (he.trans hR0.symm)
    norm_num at hh
  have chooseC : ∃ i : Fin 2, planarCross (a-C i) (R 1-a)≠0 := by
    by_contra hn
    push Not at hn
    have negCross (v w : Space) : planarCross (-v) w = -planarCross v w := by
      simp [planarCross,PiLp.neg_apply]; ring
    have hz0 : planarCross (c-a) (R 1-a)=0 := by
      have hh := hn 0
      change planarCross (a-c) (R 1-a)=0 at hh
      rw [show a-c=-(c-a) by module,negCross] at hh
      linarith
    have hz1 : planarCross (d-a) (R 1-a)=0 := by
      have hh := hn 1
      change planarCross (a-d) (R 1-a)=0 at hh
      rw [show a-d=-(d-a) by module,negCross] at hh
      linarith
    have hz := planar_common_zeros (c-a) (d-a) (R 1-a)
      (by simp [PiLp.sub_apply,hR2 1 h1,ha2]) hind hz0 hz1
    exact hRa (sub_eq_zero.mp hz)
  obtain ⟨i,hi⟩ := chooseC
  obtain ⟨Uc,hUc,planeB⟩ := hNC i
  obtain ⟨P,hP,hP0,hinjP,hmemP⟩ := B.local_arc (C i) (hC i) (Uc ∩ V i)
    (inter_mem hUc (hV i))
  have hP2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : P t 2=0 :=
    planeB _ ⟨(hmemP t ht).1,(hmemP t ht).2.1⟩
  have hPne : P 0≠P 1 := by
    intro he
    have hh := hinjP h0 h1 he
    norm_num at hh
  apply hopf_from_planar_arcs A.compact B.compact apart nonsep hAh hBh R P
    hR.continuousOn hP.continuousOn (fun t ht => (hmemR t ht).1)
    (fun t ht => (hmemP t ht).1) hR2 hP2 (g i)
  · intro r hr b hb
    apply hgap i (R r) ?_ (P b) (hmemP b hb).2.2
    fin_cases i
    · exact (hmemR r hr).2.2.1
    · exact (hmemR r hr).2.2.2
  · apply planar_chords_geometry (R 0) (R 1) (P 0) (P 1) (hP2 0 h0) (hP2 1 h1) hPne
    simpa only [hR0,hP0] using hi

end
end Trefoil.Hopf


/- Source module: HopfStraddledHorizontal -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

/-- The complete straddled-crossing lemma in horizontal coordinates. Both
branches are proved from the continuous embedded rings: off-plane accumulation
and entirely planar source neighborhoods. -/
theorem hopf_from_horizontal_straddled_crossing (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsep : ¬SphereSeparated A.carrier B.carrier)
    (hAh : Straddles A.carrier (fun v => v 2)) (hBh : Straddles B.carrier (fun v => v 2))
    (a b c d : Space) (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hc : c ∈ B.carrier) (hd : d ∈ B.carrier)
    (ha2 : a 2=0) (hb2 : b 2=0) (hc2 : c 2=0) (hd2 : d 2=0)
    (hD : planarCross (b-a) (d-c)≠0)
    (lam mu : ℝ) (hl0 : 0<lam) (hl1 : lam<1) (hm0 : 0<mu) (hm1 : mu<1)
    (heq : a+lam • (b-a)=c+mu • (d-c)) :
    InscribedHopfTriangles A.carrier B.carrier := by
  have hheight (v : Space) : det3 (b-a) (d-c) (v-a)=planarCross (b-a) (d-c)*v 2 :=
    horizontal_determinant a (d-c) b v ha2 (by simp [PiLp.sub_apply,hd2,hc2]) hb2
  have hs : Straddles A.carrier (fun v => det3 (b-a) (d-c) (v-a)) := by
    simpa only [hheight] using straddles_mul hAh _ hD
  have ht : Straddles B.carrier (fun v => det3 (b-a) (d-c) (v-a)) := by
    simpa only [hheight] using straddles_mul hBh _ hD
  rcases straddled_crossing_hopf_or_planar_neighborhoods a b c d ha hb hc hd lam mu
    hl0 hl1 hm0 hm1 heq hs ht with hh | hn
  · exact hh
  · have hca : c-a=lam • (b-a)-mu • (d-c) := by
      calc
        c-a=(c+mu • (d-c))-a-mu • (d-c) := by module
        _ = _ := by rw [← heq]; module
    have hda : d-a=(d-c)+(c-a) := by module
    have hcross : planarCross (c-a) (d-a)=lam*planarCross (b-a) (d-c) := by
      rw [hda,hca]
      simp [planarCross,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
      ring
    have hind : planarCross (c-a) (d-a)≠0 := by rw [hcross]; exact mul_ne_zero hl0.ne' hD
    have localPlane (i : Fin 4) : ∃ U ∈ 𝓝 (![a,b,c,d] i),
        ∀ v ∈ crossingSource A.carrier B.carrier i.castSucc.castSucc ∩ U, v 2=0 := by
      obtain ⟨U,hU,he,hplane⟩ := hn i
      refine ⟨U,hU.mem_nhds he,?_⟩
      intro v hv
      have hz := hplane v hv.1 hv.2
      rw [hheight] at hz
      exact (mul_eq_zero.mp hz).resolve_left hD
    exact hopf_from_three_planar_neighborhoods A B apart nonsep hAh hBh a c d ha hc hd
      ha2 hc2 hd2 hind (localPlane 0) (localPlane 2) (localPlane 3)

end
end Trefoil.Hopf


/- Source module: HopfStraddledCrossing -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

def ContinuousRing.mapHomeomorph (K : ContinuousRing) (F : Space ≃ₜ Space) : ContinuousRing where
  curve := F ∘ K.curve
  embedded := F.isEmbedding.comp K.embedded

theorem ContinuousRing.mapHomeomorph_carrier (K : ContinuousRing) (F : Space ≃ₜ Space) :
    (K.mapHomeomorph F).carrier = F '' K.carrier := by
  exact Set.range_comp F K.curve

theorem inscribed_hopf_affine_image {S T : Set Space} (h : InscribedHopfTriangles S T)
    (E : Space ≃ᵃ[ℝ] Space) : InscribedHopfTriangles (E '' S) (E '' T) := by
  obtain ⟨R,B,hR,hB,hiR,hiB,hh⟩ := h
  have hull (v : Fin 3 → Space) :
      convexHull ℝ (range (E ∘ v)) = E '' convexHull ℝ (range v) := by
    rw [range_comp]
    exact (E.toAffineMap.image_convexHull (range v)).symm
  refine ⟨E ∘ R,E ∘ B,(fun i => mem_image_of_mem E (hR i)),
    (fun i => mem_image_of_mem E (hB i)),hiR.map' E.toAffineMap E.injective,
    hiB.map' E.toAffineMap E.injective,?_⟩
  rw [hull,hull,E.intrinsicFrontier_image,E.intrinsicFrontier_image,← Set.image_union]
  exact affine_hopf hh E

/-- Full straddled-crossing theorem, in arbitrary spatial coordinates. The
coordinate normalization is an actual affine equivalence, and the conclusion
is transported back to the original source rings. -/
theorem hopf_from_straddled_crossing (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsep : ¬SphereSeparated A.carrier B.carrier)
    (a b c d : Space) (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hc : c ∈ B.carrier) (hd : d ∈ B.carrier)
    (lam mu : ℝ) (hl0 : 0<lam) (hl1 : lam<1) (hm0 : 0<mu) (hm1 : mu<1)
    (heq : a+lam • (b-a)=c+mu • (d-c))
    (hA : Straddles A.carrier (fun v => det3 (b-a) (d-c) (v-a)))
    (hB : Straddles B.carrier (fun v => det3 (b-a) (d-c) (v-a))) :
    InscribedHopfTriangles A.carrier B.carrier := by
  obtain ⟨z,hz,hz0⟩ := hA.1
  let D := det3 (b-a) (d-c) (z-a)
  have hD : 0<D := hz0
  let E := threeFrame a (b-a) (d-c) (z-a) hD.ne'
  let F := affineSpaceHomeomorph E.symm
  let A' := A.mapHomeomorph F
  let B' := B.mapHomeomorph F
  have carrierA : A'.carrier=E.symm '' A.carrier := A.mapHomeomorph_carrier F
  have carrierB : B'.carrier=E.symm '' B.carrier := B.mapHomeomorph_carrier F
  have apart' : Disjoint A'.carrier B'.carrier := by
    rw [carrierA,carrierB]
    apply Set.disjoint_left.mpr
    rintro v ⟨x,hx,hxv⟩ ⟨y,hy,hyv⟩
    have hxy := E.symm.injective (hxv.trans hyv.symm)
    exact Set.disjoint_left.mp apart hx (hxy ▸ hy)
  have nonsep' : ¬SphereSeparated A'.carrier B'.carrier := by
    intro hn
    apply nonsep
    apply sphereSeparated_pullback F
    change SphereSeparated (E.symm '' A.carrier) (E.symm '' B.carrier)
    simpa only [carrierA,carrierB] using hn
  have frameHeight (v : Space) : det3 (b-a) (d-c) (v-a)=D*(E.symm v) 2 := by
    have he : v=E (E.symm v) := (E.apply_symm_apply v).symm
    conv_lhs => rw [he,threeFrame_apply]
    simp [D,det3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
    ring
  have straddle (S : Set Space) (hs : Straddles S (fun v => det3 (b-a) (d-c) (v-a))) :
      Straddles (E.symm '' S) (fun v => v 2) := by
    obtain ⟨⟨p,hp,hp0⟩,q,hq,hq0⟩ := hs
    dsimp only at hp0 hq0
    rw [frameHeight] at hp0 hq0
    refine ⟨⟨E.symm p,mem_image_of_mem _ hp,?_⟩,E.symm q,mem_image_of_mem _ hq,?_⟩
    · exact (mul_pos_iff.mp hp0).resolve_right (by rintro ⟨hn,_⟩; linarith) |>.2
    · exact (mul_neg_iff.mp hq0).resolve_right (by rintro ⟨hn,_⟩; linarith) |>.2
  have hA' : Straddles A'.carrier (fun v => v 2) := by rw [carrierA]; exact straddle _ hA
  have hB' : Straddles B'.carrier (fun v => v 2) := by rw [carrierB]; exact straddle _ hB
  let a' : Space := !₂[0,0,0]
  let b' : Space := !₂[1,0,0]
  let c' : Space := !₂[lam,-mu,0]
  let d' : Space := !₂[lam,1-mu,0]
  have ea : E a'=a := by rw [threeFrame_apply]; simp [a']
  have eb : E b'=b := by rw [threeFrame_apply]; simp [b']
  have ec : E c'=c := by
    rw [threeFrame_apply]
    change lam • (b-a)+(-mu) • (d-c)+0 • (z-a)+a=c
    rw [zero_smul,add_zero,neg_smul]
    calc
      lam • (b-a) + -(mu • (d-c))+a=(a+lam • (b-a))-mu • (d-c) := by module
      _ = c := by rw [heq]; module
  have ed : E d'=d := by
    rw [threeFrame_apply]
    change lam • (b-a)+(1-mu) • (d-c)+0 • (z-a)+a=d
    rw [zero_smul,add_zero]
    calc
      lam • (b-a)+(1-mu) • (d-c)+a=(a+lam • (b-a))-mu • (d-c)+(d-c) := by module
      _ = d := by rw [heq]; module
  have ha' : a' ∈ A'.carrier := by rw [carrierA]; exact ⟨a,ha,by rw [← ea,E.symm_apply_apply]⟩
  have hb' : b' ∈ A'.carrier := by rw [carrierA]; exact ⟨b,hb,by rw [← eb,E.symm_apply_apply]⟩
  have hc' : c' ∈ B'.carrier := by rw [carrierB]; exact ⟨c,hc,by rw [← ec,E.symm_apply_apply]⟩
  have hd' : d' ∈ B'.carrier := by rw [carrierB]; exact ⟨d,hd,by rw [← ed,E.symm_apply_apply]⟩
  have hD' : planarCross (b'-a') (d'-c')≠0 := by
    simp [a',b',c',d',planarCross,PiLp.sub_apply]
  have crossing : a'+lam • (b'-a')=c'+mu • (d'-c') := by
    ext j; fin_cases j <;> simp [a',b',c',d',PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
  have hh := hopf_from_horizontal_straddled_crossing A' B' apart' nonsep' hA' hB'
    a' b' c' d' ha' hb' hc' hd' (by rfl) (by rfl) (by rfl) (by rfl)
    hD' lam mu hl0 hl1 hm0 hm1 crossing
  have result := inscribed_hopf_affine_image hh E
  have undo (S : Set Space) : E '' (E.symm '' S)=S := by
    rw [Set.image_image]
    simp
  simpa only [carrierA,carrierB,undo] using result

/-- Manuscript nonsplitting, formulated using arbitrary embedded separating
spheres, implies the separation hypothesis used by the construction. -/
theorem continuousRing_straddled_crossing_hopf (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier)
    (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (a b c d : Space) (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hc : c ∈ B.carrier) (hd : d ∈ B.carrier)
    (lam mu : ℝ) (hl0 : 0<lam) (hl1 : lam<1) (hm0 : 0<mu) (hm1 : mu<1)
    (heq : a+lam • (b-a)=c+mu • (d-c))
    (hA : Straddles A.carrier (fun v => det3 (b-a) (d-c) (v-a)))
    (hB : Straddles B.carrier (fun v => det3 (b-a) (d-c) (v-a))) :
    InscribedHopfTriangles A.carrier B.carrier :=
  hopf_from_straddled_crossing A B apart (not_sphereSeparated_of_no_embedded_separator nonsplit)
    a b c d ha hb hc hd lam mu hl0 hl1 hm0 hm1 heq hA hB

end
end Trefoil.Hopf


/- Source module: HopfGlobalSections -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

/-- Two distinct points at height zero in a triangle's affine span, together
with a vertex of nonzero height, force the triangle to be nondegenerate. -/
theorem triangle_independent_of_section (R : Fin 3 → Space) (h : Space →ᵃ[ℝ] ℝ)
    (p q : Space) (hp : p ∈ affineSpan ℝ (range R)) (hq : q ∈ affineSpan ℝ (range R))
    (hp0 : h p=0) (hq0 : h q=0) (hpq : p≠q) (j : Fin 3) (hj : h (R j)≠0) :
    AffineIndependent ℝ R := by
  rw [affineIndependent_iff_not_collinear]
  intro hcol
  have hcq : Collinear ℝ (insert q (range R)) :=
    (collinear_insert_iff_of_mem_affineSpan hq).mpr hcol
  have hcp : p ∈ affineSpan ℝ (insert q (range R)) :=
    affineSpan_mono ℝ (subset_insert q _) hp
  have hcpq : Collinear ℝ (insert p (insert q (range R))) :=
    (collinear_insert_iff_of_mem_affineSpan hcp).mpr hcq
  have hline : R j ∈ line[ℝ,p,q] := hcpq.mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) hpq
  have hle : line[ℝ,p,q] ≤ (affineSpan ℝ ({0} : Set ℝ)).comap h := by
    apply affineSpan_le.mpr
    intro x hx
    rcases hx with rfl | hx
    · simpa [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton] using hp0
    · have hxq : x=q := mem_singleton_iff.mp hx
      subst x
      simpa [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton] using hq0
  have hz := hle hline
  exact hj (by simpa [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton] using hz)

theorem vertex_opposite_edge_open_section (a u v w : Space) (hw : inOpenBase u v w) :
    openSegment ℝ a w ⊆ intrinsicInterior ℝ (convexHull ℝ (range ![a,u,v])) := by
  obtain ⟨s,hs0,hs1,he⟩ := hw
  intro x hx
  obtain ⟨α,β,ha,hb,hs,rfl⟩ := hx
  apply positiveTriangle_intrinsicInterior
  refine ⟨α,β*(1-s),β*s,ha,mul_pos hb (by linarith),mul_pos hb hs0,?_,?_⟩
  · nlinarith
  · rw [he]; module

/-- The open section between two adjacent edges lies strictly inside the
triangle, including when the second endpoint is the opposite vertex. -/
theorem adjacent_edges_open_section (a u v p q : Space)
    (hp : inOpenBase a u p)
    (hq : ∃ s : ℝ, 0<s ∧ s≤1 ∧ q=(1-s) • u+s • v) :
    openSegment ℝ p q ⊆ intrinsicInterior ℝ (convexHull ℝ (range ![a,u,v])) := by
  obtain ⟨r,hr0,hr1,hp⟩ := hp
  obtain ⟨s,hs0,hs1,hq⟩ := hq
  intro x hx
  obtain ⟨α,β,ha,hb,hs,rfl⟩ := hx
  apply positiveTriangle_intrinsicInterior
  refine ⟨α*(1-r),α*r+β*(1-s),β*s,mul_pos ha (by linarith),?_,mul_pos hb hs0,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hr0) (mul_nonneg hb.le (by linarith))
  · nlinarith
  · rw [hp,hq]; module

theorem triangle_height_zero_of_span (B : Fin 3 → Space) {p : Space}
    (hp : p ∈ affineSpan ℝ (range B)) : triangleHeight (B 0) (B 1) (B 2) p=0 := by
  have hv : ![B 0,B 1,B 2]=B := by ext i; fin_cases i <;> rfl
  apply triangle_height_zero
  rwa [hv]

theorem triangle_span_of_height_zero (B : Fin 3 → Space) (hB : AffineIndependent ℝ B)
    {p : Space} (hp : triangleHeight (B 0) (B 1) (B 2) p=0) : p ∈ affineSpan ℝ (range B) := by
  have hv : ![B 0,B 1,B 2]=B := by ext i; fin_cases i <;> rfl
  have hh := mem_triangle_plane_of_height_zero (B 0) (B 1) (B 2) p (hv.symm ▸ hB) hp
  rwa [hv] at hh

theorem inscribed_hopf_of_section {S T : Set Space} (R B : Fin 3 → Space)
    (hRS : ∀ i, R i ∈ S) (hBT : ∀ i, B i ∈ T)
    (hR : AffineIndependent ℝ R) (hB : AffineIndependent ℝ B)
    (p q : Space)
    (hpR : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)))
    (hpB : p ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hqB : q ∈ affineSpan ℝ (range B)) (hout : q ∉ convexHull ℝ (range B))
    (hsection : openSegment ℝ p q ⊆ intrinsicInterior ℝ (convexHull ℝ (range R)))
    (j : Fin 3) (hj : triangleHeight (B 0) (B 1) (B 2) (R j)≠0) :
    InscribedHopfTriangles S T := by
  have hplanes : affineSpan ℝ (range R)≠affineSpan ℝ (range B) := by
    intro he
    have hm := subset_affineSpan ℝ (range R) (mem_range_self j)
    rw [he] at hm
    exact hj (triangle_height_zero_of_span B hm)
  exact ⟨R,B,hRS,hBT,hR,hB,section_produces_hopf R B hR hB hplanes hpR hpB hqB hout hsection⟩

/-- A source vertex inside the other triangle and an opposite-edge section
outside it yield inscribed Hopf triangles. Nondegeneracy and distinct planes
are proved from the section data. -/
theorem inscribed_hopf_vertex_section {S T : Set Space} (a u v w : Space) (B : Fin 3 → Space)
    (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hBT : ∀ i, B i ∈ T)
    (hB : AffineIndependent ℝ B)
    (hin : a ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hw : inOpenBase u v w) (hwplane : w ∈ affineSpan ℝ (range B))
    (hout : w ∉ convexHull ℝ (range B))
    (huheight : triangleHeight (B 0) (B 1) (B 2) u≠0) :
    InscribedHopfTriangles S T := by
  let R : Fin 3 → Space := ![a,u,v]
  have amem : a ∈ convexHull ℝ (range R) := subset_convexHull ℝ _ (mem_range_self (0 : Fin 3))
  have wmem : w ∈ convexHull ℝ (range R) := by
    obtain ⟨t,ht0,ht1,rfl⟩ := hw
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (2 : Fin 3))) (by linarith) ht0.le (by ring)
  have haplane : a ∈ affineSpan ℝ (range B) := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hin)
  have hne : a≠w := by intro he; exact hout (he ▸ intrinsicInterior_subset hin)
  have hR : AffineIndependent ℝ R := triangle_independent_of_section R
    (triangleHeight (B 0) (B 1) (B 2)) a w (convexHull_subset_affineSpan (𝕜 := ℝ) _ amem)
    (convexHull_subset_affineSpan (𝕜 := ℝ) _ wmem) (triangle_height_zero_of_span B haplane)
    (triangle_height_zero_of_span B hwplane) hne 1 huheight
  have hfront : a ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)) :=
    closedBase_intrinsicFrontier hR ⟨0,by norm_num,by norm_num,by simp⟩
  exact inscribed_hopf_of_section R B (by intro i; fin_cases i <;> assumption) hBT hR hB
    a w hfront hin hwplane hout (vertex_opposite_edge_open_section a u v w hw) 1 huheight

end
end Trefoil.Hopf


/- Source module: HopfGlobalSupport -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

/-- The anchored-simplex construction in the finite-set form consumed by the
global section algorithm. Every non-anchor support point avoids the anchor line. -/
theorem ContinuousRing.anchored_finite_support (K : ContinuousRing) {a b : Space}
    (ha : a ∈ K.carrier) (hb : b ∈ intrinsicInterior ℝ (convexHull ℝ K.carrier))
    (hba : b≠a) :
    ∃ S : Finset Space, ∃ weight : Space → ℝ,
      a ∈ S ∧ (∀ x ∈ S, x ∈ K.carrier) ∧
      (∀ x ∈ S, x≠a → x ∉ affineLine a (b-a)) ∧
      (∀ x ∈ S, 0<weight x) ∧ (∑ x ∈ S, weight x)=1 ∧
      (∑ x ∈ S, weight x • x)=b := by
  classical
  obtain ⟨n,hn,hdim,v,hv0,hv,havoid,hi,hint⟩ := K.anchored_triangle_or_tetrahedron ha hb hba
  obtain ⟨C⟩ := barycentricChart_exists v hi
  have hbspan := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hint)
  have hpos := (C.positive_iff_intrinsicInterior hbspan).mpr hint
  obtain ⟨hsum,hpoint⟩ := C.reconstruct b hbspan
  let S := Finset.univ.image v
  let weight (x : Space) := C.coord b (Function.invFun v x)
  have wt (i : Fin (n+1)) : weight (v i)=C.coord b i := by
    dsimp [weight]; rw [Function.leftInverse_invFun hi.injective i]
  have inj : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), ∀ j ∈ Finset.univ, v i=v j → i=j :=
    fun _ _ _ _ h => hi.injective h
  refine ⟨S,weight,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,hv0⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hv i
  · intro x hx hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact havoid i (by intro h; subst i; exact hne hv0)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [wt]; exact hpos i
  · change ∑ x ∈ Finset.univ.image v, weight x=1
    rw [Finset.sum_image inj]
    simpa only [wt] using hsum
  · change ∑ x ∈ Finset.univ.image v, weight x • x=b
    rw [Finset.sum_image inj]
    simpa only [wt] using hpoint

theorem affine_nonneg_on_hull {S : Set Space} (f : Space →ᵃ[ℝ] ℝ)
    (h : ∀ x ∈ S, 0≤f x) : ∀ x ∈ convexHull ℝ S, 0≤f x := by
  exact convexHull_min (fun x hx => h x hx) ((convex_Ici (0 : ℝ)).affine_preimage f)

theorem affine_nonpos_on_hull {S : Set Space} (f : Space →ᵃ[ℝ] ℝ)
    (h : ∀ x ∈ S, f x≤0) : ∀ x ∈ convexHull ℝ S, f x≤0 := by
  exact convexHull_min (fun x hx => h x hx) ((convex_Iic (0 : ℝ)).affine_preimage f)

/-- A source point at a nonzero height can be reflected beyond a hull-interior
point to force an original source point of the opposite sign. -/
theorem source_straddles_at_hull_interior {S : Set Space} (f : Space →ᵃ[ℝ] ℝ)
    (p : Space) (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ S)) (hp0 : f p=0)
    (hne : ∃ x ∈ S, f x≠0) : Straddles S f := by
  obtain ⟨x,hx,hx0⟩ := hne
  obtain ⟨t,ht,hy⟩ := exists_beyond_intrinsicInterior hp
    (subset_affineSpan ℝ _ (subset_convexHull ℝ _ hx))
  have he : f (x+t • (p-x))=(1-t)*f x := by
    have hh := f.apply_lineMap x p t
    rw [show x+t • (p-x)=(1-t) • x+t • p by module]
    simpa [AffineMap.lineMap_apply_module,hp0] using hh
  rcases lt_or_gt_of_ne hx0 with hn | hpos
  · refine ⟨?_,x,hx,hn⟩
    by_contra! hall
    have hz := affine_nonpos_on_hull f hall _ hy
    rw [he] at hz
    have hh := mul_pos_of_neg_of_neg (by linarith : 1-t<0) hn
    linarith
  · refine ⟨⟨x,hx,hpos⟩,?_⟩
    by_contra! hall
    have hz := affine_nonneg_on_hull f hall _ hy
    rw [he] at hz
    have hh := mul_neg_of_neg_of_pos (by linarith : 1-t<0) hpos
    linarith

/-- Full affine span forces original-source points on both sides of every
nontrivial affine height through a hull-interior point. -/
theorem spatial_source_straddles {S : Set Space} (hspan : affineSpan ℝ S=⊤)
    (f : Space →ᵃ[ℝ] ℝ) (p : Space)
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ S)) (hp0 : f p=0)
    (hnontrivial : ∃ x, f x≠0) : Straddles S f := by
  apply source_straddles_at_hull_interior f p hp hp0
  by_contra! hzero
  have hle : affineSpan ℝ S ≤ (affineSpan ℝ ({0} : Set ℝ)).comap f := by
    apply affineSpan_le.mpr
    intro x hx
    simpa [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton] using hzero x hx
  obtain ⟨x,hx⟩ := hnontrivial
  have hm : x ∈ affineSpan ℝ S := by rw [hspan]; trivial
  exact hx (by simpa [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton] using hle hm)

end
end Trefoil.Hopf


/- Source module: HopfGlobalCrossing -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem triangle_independent_off_line (a b r : Space) (hab : a≠b)
    (hr : r ∉ affineLine a (b-a)) : AffineIndependent ℝ ![a,b,r] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro h
  have hm := h.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := r)
    (by simp) (by simp) (by simp) hab
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  apply hr
  refine ⟨t,?_⟩
  simpa [AffineMap.lineMap_apply,add_comm] using ht

/-- A proper crossing through the two mutual hull-interior anchors has both
source rings on both sides of its plane. This supplies the straddling hypotheses
from the global spatial-ring assumptions. -/
theorem spatial_anchors_crossing_hopf (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (hspanA : affineSpan ℝ A.carrier=⊤) (hspanB : affineSpan ℝ B.carrier=⊤)
    (a r b s : Space) (ha : a ∈ A.carrier) (hr : r ∈ A.carrier)
    (hb : b ∈ B.carrier) (hs : s ∈ B.carrier)
    (haB : a ∈ intrinsicInterior ℝ (convexHull ℝ B.carrier))
    (hbA : b ∈ intrinsicInterior ℝ (convexHull ℝ A.carrier))
    (hrline : r ∉ affineLine a (b-a))
    (lam mu : ℝ) (hl0 : 0<lam) (hl1 : lam<1) (hm0 : 0<mu) (hm1 : mu<1)
    (heq : a+lam • (r-a)=b+mu • (s-b)) : InscribedHopfTriangles A.carrier B.carrier := by
  have hab : a≠b := by intro he; exact Set.disjoint_left.mp apart ha (he ▸ hb)
  have hi := triangle_independent_off_line a b r hab hrline
  obtain ⟨n,hn⟩ := triangle_has_transverse_vector a b r hi
  have hbvec : b-a=lam • (r-a)-mu • (s-b) := by
    calc
      b-a=(b+mu • (s-b))-a-mu • (s-b) := by module
      _ = _ := by rw [← heq]; module
  let f := triangleHeight a r (a+(s-b))
  have eval (v : Space) : f v=det3 (r-a) (s-b) (v-a) := by simp [f,triangleHeight]
  have fa : f a=0 := by rw [eval]; simp [det3]
  have fb : f b=0 := by rw [eval,hbvec]; simp [det3,PiLp.sub_apply,PiLp.smul_apply]; ring
  have hnontrivial : ∃ x, f x≠0 := by
    refine ⟨a+n,?_⟩
    rw [eval,add_sub_cancel_left]
    intro hz
    apply hn
    rw [hbvec]
    have ee : det3 (lam • (r-a)-mu • (s-b)) n (r-a)=
        -mu*det3 (r-a) (s-b) n := by
      simp [det3,PiLp.sub_apply,PiLp.smul_apply]; ring
    rw [ee,hz,mul_zero]
  have hA := spatial_source_straddles hspanA f b hbA fb hnontrivial
  have hB := spatial_source_straddles hspanB f a haB fa hnontrivial
  apply continuousRing_straddled_crossing_hopf A B apart nonsplit a r b s ha hr hb hs
    lam mu hl0 hl1 hm0 hm1 heq
  · simpa only [Straddles,eval] using hA
  · simpa only [Straddles,eval] using hB

/-- A chord from a strict interior point to a point beyond the anchor's
barycentric supporting line exits through the interior of an anchor-incident
edge. The off-line condition excludes exit at the anchor itself. -/
theorem triangle_exit_anchor_edge (B : Fin 3 → Space) (hB : AffineIndependent ℝ B)
    (C : BarycentricChart B) (a r : Space)
    (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hrspan : r ∈ affineSpan ℝ (range B)) (hr0 : 1<C.coord r 0)
    (hrline : r ∉ affineLine a (B 0-a)) :
    ∃ j : Fin 3, j≠0 ∧ ∃ lam mu : ℝ, 0<lam ∧ lam<1 ∧ 0<mu ∧ mu<1 ∧
      a+lam • (r-a)=B 0+mu • (B j-B 0) := by
  have haSpan := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset ha)
  have haPos := (C.positive_iff_intrinsicInterior haSpan).mpr ha
  have hout : r ∉ convexHull ℝ (range B) := by
    intro hh
    have hn := C.nonneg_of_mem_convexHull hh
    have hsum := (C.reconstruct r hrspan).1
    simp only [Fin.sum_univ_three] at hsum
    linarith [hn 1,hn 2]
  obtain ⟨p,hp,hfront⟩ := simplex_first_boundary_hit B hB ha hrspan hout
  obtain ⟨α,β,ha0,hb0,hab,he⟩ := hp
  have hb1 : β<1 := by linarith
  have haeq : α=1-β := by linarith
  have hpEq : p=(1-β) • a+β • r := by rw [← haeq]; exact he.symm
  have hpSpan := convexHull_subset_affineSpan (𝕜 := ℝ) _
    (intrinsicFrontier_subset ((finite_range B).isCompact_convexHull (𝕜 := ℝ)).isClosed hfront)
  have hpPos := (C.frontier_iff hpSpan).mp hfront
  obtain ⟨hsum,hpoint⟩ := C.reconstruct p hpSpan
  have hcoord : C.coord p=(1-β) • C.coord a+β • C.coord r := by
    rw [hpEq]
    simpa only [AffineMap.lineMap_apply_module] using C.coord.apply_lineMap a r β
  have hp0 : 0<C.coord p 0 := by
    rw [hcoord]
    change 0<(1-β)*C.coord a 0+β*C.coord r 0
    exact add_pos (mul_pos (by linarith) (haPos 0)) (mul_pos hb0 (by linarith))
  have hpb : p≠B 0 := by
    intro hpb
    apply hrline
    have hid : β • (r-a)=B 0-a := by
      rw [← hpb,hpEq]; module
    refine ⟨β⁻¹,?_⟩
    dsimp only
    rw [← hid,smul_smul,inv_mul_cancel₀ hb0.ne',one_smul]
    module
  have incident (j k : Fin 3) (hkj : j≠k)
      (hcoord0 : C.coord p k=0)
      (hsum' : C.coord p 0+C.coord p j=1)
      (hpoint' : C.coord p 0 • B 0+C.coord p j • B j=p) :
      ∃ mu : ℝ, 0<mu ∧ mu<1 ∧ p=B 0+mu • (B j-B 0) := by
    have hjp : 0<C.coord p j := by
      have hn := hpPos.1 j
      by_contra! hn'
      have hz : C.coord p j=0 := le_antisymm hn' hn
      have hz0 : C.coord p 0=1 := by linarith
      rw [hz,hz0,one_smul,zero_smul,add_zero] at hpoint'
      exact hpb hpoint'.symm
    refine ⟨C.coord p j,hjp,by linarith,?_⟩
    have hh : C.coord p 0=1-C.coord p j := by linarith
    calc
      p = C.coord p 0 • B 0+C.coord p j • B j := hpoint'.symm
      _ = _ := by rw [hh]; module
  obtain ⟨k,hk⟩ := hpPos.2
  fin_cases k
  · exact False.elim (hp0.ne' hk)
  · change C.coord p 1=0 at hk
    have hs : C.coord p 0+C.coord p 2=1 := by simpa [Fin.sum_univ_three,hk] using hsum
    have hp' : C.coord p 0 • B 0+C.coord p 2 • B 2=p := by simpa [Fin.sum_univ_three,hk] using hpoint
    obtain ⟨mu,hm0,hm1,hmu⟩ := incident 2 1 (by decide) hk hs hp'
    refine ⟨2,by decide,β,mu,hb0,hb1,hm0,hm1,?_⟩
    rw [← hmu,hpEq]; module
  · change C.coord p 2=0 at hk
    have hs : C.coord p 0+C.coord p 1=1 := by simpa [Fin.sum_univ_three,hk] using hsum
    have hp' : C.coord p 0 • B 0+C.coord p 1 • B 1=p := by simpa [Fin.sum_univ_three,hk] using hpoint
    obtain ⟨mu,hm0,hm1,hmu⟩ := incident 1 2 (by decide) hk hs hp'
    refine ⟨1,by decide,β,mu,hb0,hb1,hm0,hm1,?_⟩
    rw [← hmu,hpEq]; module

end
end Trefoil.Hopf


/- Source module: HopfSpatialTriangle -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem affine_apply_blend (f : Space →ᵃ[ℝ] ℝ) (a b : Space) (α β : ℝ)
    (hs : α+β=1) : f (α • a+β • b)=α*f a+β*f b := by
  have ha : α=1-β := by linarith
  rw [ha]
  simpa [AffineMap.lineMap_apply_module] using f.apply_lineMap a b β

theorem affine_zero_on_line (f : Space →ᵃ[ℝ] ℝ) (a b : Space)
    (ha : f a=0) (hb : f b=0) {x : Space} (hx : x ∈ affineLine a (b-a)) : f x=0 := by
  obtain ⟨t,rfl⟩ := hx
  dsimp only
  rw [show a+t • (b-a)=(1-t) • a+t • b by module,
    affine_apply_blend f a b (1-t) t (by ring),ha,hb]
  ring

theorem openBase_of_opposite_height (f : Space →ᵃ[ℝ] ℝ) (u v w : Space)
    (hu : 0<f u) (hv : f v<0) (hw : f w=0) (hseg : w ∈ segment ℝ u v) :
    inOpenBase u v w := by
  obtain ⟨α,β,ha,hb,hs,he⟩ := hseg
  have hf : α*f u+β*f v=0 := by rw [← affine_apply_blend f u v α β hs,he,hw]
  have ha0 : 0<α := by
    by_contra! hn
    have hz : α=0 := le_antisymm hn ha
    have hβ : β=1 := by linarith
    rw [hz,hβ] at hf
    nlinarith
  have hb0 : 0<β := by
    by_contra! hn
    have hz : β=0 := le_antisymm hn hb
    have hα : α=1 := by linarith
    rw [hz,hα] at hf
    nlinarith
  refine ⟨β,hb0,by linarith,?_⟩
  rw [← show α=1-β by linarith]
  exact he.symm

/-- Complete global blue-triangle case for two spatial continuous rings.
The finite section and both of its sign cases are constructed from the mutual
anchors and an actual anchored blue triangle. -/
theorem spatial_blue_triangle_hopf (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (hspanA : affineSpan ℝ A.carrier=⊤) (hspanB : affineSpan ℝ B.carrier=⊤)
    (a b : Space) (ha : a ∈ A.carrier) (hb : b ∈ B.carrier)
    (haB : a ∈ intrinsicInterior ℝ (convexHull ℝ B.carrier))
    (hbA : b ∈ intrinsicInterior ℝ (convexHull ℝ A.carrier))
    (V : Fin 3 → Space) (hV0 : V 0=b) (hVB : ∀ i, V i ∈ B.carrier)
    (hV : AffineIndependent ℝ V)
    (haV : a ∈ intrinsicInterior ℝ (convexHull ℝ (range V))) :
    InscribedHopfTriangles A.carrier B.carrier := by
  classical
  have hba : b≠a := by intro he; exact Set.disjoint_left.mp apart ha (he ▸ hb)
  obtain ⟨S,weight,haS,hSA,havoid,hw,hsum,hpoint⟩ := A.anchored_finite_support ha hbA hba
  obtain ⟨C⟩ := barycentricChart_exists V hV
  let height := triangleHeight (V 0) (V 1) (V 2)
  let value : Space →ᵃ[ℝ] ℝ :=
    (LinearMap.proj (0 : Fin 3)).toAffineMap.comp C.coord - AffineMap.const ℝ Space 1
  have val (x : Space) : value x=C.coord x 0-1 := rfl
  have hbspan : b ∈ affineSpan ℝ (range V) := hV0 ▸ subset_affineSpan ℝ _ (mem_range_self (0 : Fin 3))
  have haspan := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset haV)
  have hbheight : height b=0 := triangle_height_zero_of_span V hbspan
  have haheight : height a=0 := triangle_height_zero_of_span V haspan
  have hbvalue : value b=0 := by rw [val,← hV0,C.vertex]; simp
  have havalue : value a<0 := by
    have hp := (C.positive_iff_intrinsicInterior haspan).mpr haV
    have hs := (C.reconstruct a haspan).1
    simp only [Fin.sum_univ_three] at hs
    rw [val]
    linarith [hp 1,hp 2]
  have hnontrivial : ∃ x, height x≠0 := by
    have vt : ![V 0,V 1,V 2]=V := by ext i; fin_cases i <;> rfl
    obtain ⟨n,hn⟩ := triangle_has_transverse_vector (V 0) (V 1) (V 2) (vt.symm ▸ hV)
    refine ⟨V 0+n,?_⟩
    have he : height (V 0+n) = -det3 (V 1-V 0) n (V 2-V 0) := by
      simp [height,triangleHeight,det3,PiLp.add_apply,PiLp.sub_apply]; ring
    rw [he]; exact neg_ne_zero.mpr hn
  obtain ⟨t,htA,ht⟩ := (spatial_source_straddles hspanA height b hbA hbheight hnontrivial).1
  let R := insert t S
  have hSR : S ⊆ R := Finset.subset_insert _ _
  have hRA (x : Space) (hx : x ∈ R) : x ∈ A.carrier := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact htA
    · exact hSA x hx
  have haHull : a ∈ convexHull ℝ (S : Set Space) := subset_convexHull ℝ _ haS
  obtain ⟨u,hu,v,hv,w,hup,hvn,hmax,hwseg,hwheight,hwvalue,hwformula,hwzero⟩ :=
    finite_affine_section S R hSR weight b a height value hw hsum hpoint
      hbheight hbvalue haHull haheight havalue ⟨t,Finset.mem_insert_self _ _,ht⟩
  have hwplane : w ∈ affineSpan ℝ (range V) := triangle_span_of_height_zero V hV hwheight
  have hwout : w ∉ convexHull ℝ (range V) := by
    intro hm
    have hn := C.nonneg_of_mem_convexHull hm
    have hs := (C.reconstruct w hwplane).1
    simp only [Fin.sum_univ_three] at hs
    rw [val] at hwvalue
    linarith [hn 1,hn 2]
  rcases lt_or_eq_of_le hvn with hvneg | hvzero
  · exact inscribed_hopf_vertex_section a u v w V ha (hRA u hu) (hSA v hv) hVB hV haV
      (openBase_of_opposite_height height u v w hup hvneg hwheight hwseg) hwplane hwout hup.ne'
  · have hwv : w=v := hwzero hvzero
    have hvne : v≠a := by
      intro he
      rw [hwv,he] at hwvalue
      linarith
    have hvline : v ∉ affineLine a (b-a) := havoid v hv hvne
    have hvplane : v ∈ affineSpan ℝ (range V) := hwv ▸ hwplane
    have hvvalue : 1<C.coord v 0 := by rw [hwv,val] at hwvalue; linarith
    obtain ⟨j,hj,lam,mu,hl0,hl1,hm0,hm1,heq⟩ := triangle_exit_anchor_edge V hV C a v
      haV hvplane hvvalue (by simpa only [hV0] using hvline)
    rw [hV0] at heq
    exact spatial_anchors_crossing_hopf A B apart nonsplit hspanA hspanB a v b (V j)
      ha (hSA v hv) hb (hVB j) haB hbA hvline lam mu hl0 hl1 hm0 hm1 heq

end
end Trefoil.Hopf


/- Source module: HopfPlanarCut -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem InscribedHopfTriangles.symm {S T : Set Space} (h : InscribedHopfTriangles S T) :
    InscribedHopfTriangles T S := by
  obtain ⟨R,B,hR,hB,hiR,hiB,hh⟩ := h
  exact ⟨B,R,hB,hR,hiB,hiR,by simpa only [union_comm] using hh⟩

theorem affine_zero_on_span {S : Set Space} (f : Space →ᵃ[ℝ] ℝ)
    (hz : ∀ x ∈ S, f x=0) {x : Space} (hx : x ∈ affineSpan ℝ S) : f x=0 := by
  have hle : affineSpan ℝ S ≤ (affineSpan ℝ ({0} : Set ℝ)).comap f := by
    apply affineSpan_le.mpr
    intro x hx
    simpa [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton] using hz x hx
  simpa [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton] using hle hx

theorem height_chord_cut (f : Space →ᵃ[ℝ] ℝ) (s t : Space) (hs : 0<f s) (ht : f t<0) :
    ∃ q, inOpenBase s t q ∧ f q=0 := by
  let lam := f s/(f s-f t)
  have hd : 0<f s-f t := by linarith
  have hl0 : 0<lam := div_pos hs hd
  have hl1 : lam<1 := (div_lt_one hd).mpr (by linarith)
  refine ⟨(1-lam) • s+lam • t,⟨lam,hl0,hl1,rfl⟩,?_⟩
  rw [affine_apply_blend f s t (1-lam) lam (by ring)]
  dsimp [lam]
  field_simp
  ring

theorem ContinuousRing.positive_point_off_height_line (K : ContinuousRing)
    (f : Space →ᵃ[ℝ] ℝ) (a t : Space) (ha : f a=0) (ht : f t<0)
    (hpos : ∃ s ∈ K.carrier, 0<f s) :
    ∃ s ∈ K.carrier, 0<f s ∧ s ∉ affineLine a (t-a) := by
  have cf : Continuous f := f.continuous_of_finiteDimensional
  obtain ⟨m,hm,hmax⟩ := K.compact.exists_isMaxOn K.nonempty cf.continuousOn
  obtain ⟨s,hs,hsp⟩ := hpos
  have hmpos : 0<f m := hsp.trans_le (hmax hs)
  by_contra! hall
  have hmline : m ∈ affineLine a (t-a) := hall m hm hmpos
  have eval (r : ℝ) : f (a+r • (t-a))=r*f t := by
    rw [show a+r • (t-a)=(1-r) • a+r • t by module,
      affine_apply_blend f a t (1-r) r (by ring),ha]
    ring
  have hinj : InjOn f (affineLine a (t-a)) := by
    rintro x ⟨r,rfl⟩ y ⟨s,rfl⟩ hxy
    dsimp only at hxy ⊢
    rw [eval,eval] at hxy
    have he : r=s := (mul_right_cancel₀ ht.ne hxy)
    rw [he]
  have hcl := K.escape_at_coordinate_max (affineLine a (t-a)) f cf hinj ⟨hm,hmline⟩
    (fun x hx => hmax hx.1)
  have hnb : {x | 0<f x} ∈ 𝓝 m :=
    (cf.tendsto m) (show Ioi (0 : ℝ) ∈ 𝓝 (f m) from isOpen_Ioi.mem_nhds hmpos)
  obtain ⟨x,hxp,hxK,hxoff⟩ := (mem_closure_iff_nhds.mp hcl) _ hnb
  exact hxoff (hall x hxK hxp)

/-- Original opposite-height source points can be chosen with their planar
cut distinct from a prescribed anchor. This closes the planar-case chord choice. -/
theorem ContinuousRing.height_chord_avoids_anchor (K : ContinuousRing)
    (f : Space →ᵃ[ℝ] ℝ) (a : Space) (ha : f a=0) (h : Straddles K.carrier f) :
    ∃ s ∈ K.carrier, ∃ t ∈ K.carrier, ∃ q,
      0<f s ∧ f t<0 ∧ inOpenBase s t q ∧ f q=0 ∧ q≠a := by
  obtain ⟨t,htK,ht⟩ := h.2
  obtain ⟨s,hsK,hs,hsoff⟩ := K.positive_point_off_height_line f a t ha ht h.1
  obtain ⟨q,hq,hq0⟩ := height_chord_cut f s t hs ht
  refine ⟨s,hsK,t,htK,q,hs,ht,hq,hq0,?_⟩
  intro hqa
  obtain ⟨lam,hl0,hl1,he⟩ := hq
  have hid : (1-lam) • (s-a)=(-lam) • (t-a) := by
    calc
      (1-lam) • (s-a)=((1-lam) • s+lam • t)-a-lam • (t-a) := by module
      _ = _ := by rw [← he,hqa]; module
  apply hsoff
  refine ⟨(1-lam)⁻¹*(-lam),?_⟩
  dsimp only
  rw [← smul_smul,← hid,smul_smul,inv_mul_cancel₀ (by linarith : 1-lam≠0),one_smul]
  module

/-- Nonsplitting forces the other source to take both signs of a nontrivial
height that vanishes on the planar source. -/
theorem planar_nonsplit_straddles (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (f : Space →ᵃ[ℝ] ℝ) (hzero : ∀ x ∈ A.carrier, f x=0)
    (hnontrivial : ∃ x, f x≠0) : Straddles B.carrier f := by
  obtain ⟨a,ha⟩ := A.nonempty
  have hfa := hzero a ha
  obtain ⟨o,ho⟩ := hnontrivial
  have hop : ∃ p, 0<f p := by
    rcases lt_or_gt_of_ne ho with hn | hp
    · refine ⟨2 • a-o,?_⟩
      have he : f (2 • a-o)= -f o := by
        rw [show 2 • a-o=(1-(-1:ℝ)) • a+(-1:ℝ) • o by module,
          affine_apply_blend f a o _ _ (by ring),hfa]
        ring
      rw [he]; linarith
    · exact ⟨o,hp⟩
  obtain ⟨p,hp⟩ := hop
  let n := 2 • a-p
  have hn : f n<0 := by
    have he : f n= -f p := by
      change f (2 • a-p)= -f p
      rw [show 2 • a-p=(1-(-1:ℝ)) • a+(-1:ℝ) • p by module,
        affine_apply_blend f a p _ _ (by ring),hfa]
      ring
    rw [he]; linarith
  have hit (o : Space) := continuousRing_radial_hit A B apart nonsplit o
  obtain ⟨x,hx,y,hy,t,ht0,ht1,he⟩ := hit p
  obtain ⟨u,hu,v,hv,s,hs0,hs1,he'⟩ := hit n
  refine ⟨⟨y,hy,?_⟩,v,hv,?_⟩
  · rw [he,affine_apply_blend f p x _ _ (by ring),hzero x hx]
    simpa using mul_pos (by linarith : 0<1-t) hp
  · rw [he',affine_apply_blend f n u _ _ (by ring),hzero u hu]
    simpa using mul_neg_of_pos_of_neg (by linarith : 0<1-s) hn

end
end Trefoil.Hopf


/- Source module: HopfPlanarGlobal -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem triangleHeight_nontrivial (V : Fin 3 → Space) (hV : AffineIndependent ℝ V) :
    ∃ x, triangleHeight (V 0) (V 1) (V 2) x≠0 := by
  have vt : ![V 0,V 1,V 2]=V := by ext i; fin_cases i <;> rfl
  obtain ⟨n,hn⟩ := triangle_has_transverse_vector (V 0) (V 1) (V 2) (vt.symm ▸ hV)
  refine ⟨V 0+n,?_⟩
  have he : triangleHeight (V 0) (V 1) (V 2) (V 0+n) = -det3 (V 1-V 0) n (V 2-V 0) := by
    simp [triangleHeight,det3,PiLp.add_apply,PiLp.sub_apply]; ring
  rw [he]; exact neg_ne_zero.mpr hn

theorem inscribed_hopf_edge_vertex_section {S T : Set Space} (a u v q : Space) (B : Fin 3 → Space)
    (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hBT : ∀ i, B i ∈ T)
    (hB : AffineIndependent ℝ B)
    (hin : q ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hq : inOpenBase u v q) (haplane : a ∈ affineSpan ℝ (range B))
    (hout : a ∉ convexHull ℝ (range B))
    (huheight : triangleHeight (B 0) (B 1) (B 2) u≠0) :
    InscribedHopfTriangles S T := by
  let R : Fin 3 → Space := ![u,v,a]
  have amem : a ∈ convexHull ℝ (range R) := subset_convexHull ℝ _ (mem_range_self (2 : Fin 3))
  have qmem : q ∈ convexHull ℝ (range R) := by
    obtain ⟨t,ht0,ht1,rfl⟩ := hq
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3))) (by linarith) ht0.le (by ring)
  have hqplane := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hin)
  have hne : q≠a := by intro he; exact hout (he ▸ intrinsicInterior_subset hin)
  have hR : AffineIndependent ℝ R := triangle_independent_of_section R
    (triangleHeight (B 0) (B 1) (B 2)) q a (convexHull_subset_affineSpan (𝕜 := ℝ) _ qmem)
    (convexHull_subset_affineSpan (𝕜 := ℝ) _ amem) (triangle_height_zero_of_span B hqplane)
    (triangle_height_zero_of_span B haplane) hne 0 huheight
  have hfront : q ∈ intrinsicFrontier ℝ (convexHull ℝ (range R)) := openBase_intrinsicFrontier hR hq
  have hrange : range R=range ![a,u,v] := by
    ext x; simp [R,Matrix.range_cons,Matrix.range_empty]; tauto
  have hsection : openSegment ℝ q a ⊆ intrinsicInterior ℝ (convexHull ℝ (range R)) := by
    rw [openSegment_symm,hrange]
    exact vertex_opposite_edge_open_section a u v q hq
  exact inscribed_hopf_of_section R B (by intro i; fin_cases i <;> assumption) hBT hR hB
    q a hfront hin haplane hout hsection 0 huheight

/-- Complete global planar-ring case. The second ring is allowed to be wild
and need not be spatial. All source vertices, the chord avoiding the anchor,
and the boundary-avoiding triangle are constructed from nonsplitting. -/
theorem continuous_nonsplit_planar_hopf (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (hplanar : Module.finrank ℝ (vectorSpan ℝ A.carrier)≤2) :
    InscribedHopfTriangles A.carrier B.carrier := by
  classical
  obtain ⟨⟨b,hbB,hbA⟩,a,haA,haB⟩ := continuousRing_mutual_hull_interiors A B apart nonsplit
  have hba : b≠a := by intro he; exact Set.disjoint_left.mp apart haA (he ▸ hbB)
  obtain ⟨U,hU0,hUA,hUavoid,hU,hbU⟩ := A.anchored_triangle haA hbA hba hplanar
  let f := triangleHeight (U 0) (U 1) (U 2)
  have planeU : affineSpan ℝ (range U)=affineSpan ℝ A.carrier :=
    triangle_spans_planar_ring A U hU hUA hplanar
  have hzero (x : Space) (hx : x ∈ A.carrier) : f x=0 := by
    apply triangle_height_zero_of_span U
    rw [planeU]
    exact subset_affineSpan ℝ _ hx
  have hstr := planar_nonsplit_straddles A B apart nonsplit f hzero (triangleHeight_nontrivial U hU)
  obtain ⟨s,hsB,t,htB,q,hs,ht,hq,hq0,hqa⟩ := B.height_chord_avoids_anchor f a (hzero a haA) hstr
  obtain ⟨T,hT0,hTA,hT,hbT,hqboundary⟩ := A.anchored_triangle_avoiding_boundary haA hbA hba hplanar hqa
  have planeT : affineSpan ℝ (range T)=affineSpan ℝ A.carrier :=
    triangle_spans_planar_ring A T hT hTA hplanar
  have zero_mem {x : Space} (hx : f x=0) : x ∈ affineSpan ℝ (range T) := by
    rw [planeT,← planeU]
    exact triangle_span_of_height_zero U hU hx
  have mem_zero {x : Space} (hx : x ∈ affineSpan ℝ (range T)) : f x=0 := by
    rw [planeT] at hx
    exact affine_zero_on_span f hzero hx
  have nonzero_height {x : Space} (hx : f x≠0) : triangleHeight (T 0) (T 1) (T 2) x≠0 := by
    intro hz
    exact hx (mem_zero (triangle_span_of_height_zero T hT hz))
  have hqplane : q ∈ affineSpan ℝ (range T) := zero_mem hq0
  have hbplane := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hbT)
  have hfb : f b=0 := mem_zero hbplane
  by_cases hqout : q ∉ convexHull ℝ (range T)
  · exact (inscribed_hopf_vertex_section b s t q T hbB hsB htB hTA hT hbT hq hqplane hqout
      (nonzero_height hs.ne')).symm
  · have hqin : q ∈ intrinsicInterior ℝ (convexHull ℝ (range T)) := by
      by_contra hn
      apply hqboundary
      rw [← intrinsicClosure_sdiff_intrinsicInterior,intrinsicClosure_eq_closure,
        ((finite_range T).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]
      exact ⟨not_not.mp hqout,hn⟩
    obtain ⟨S,weight,hbS,hSB,havoid,hw,hsum,hpoint⟩ := B.anchored_finite_support hbB haB hba.symm
    obtain ⟨C⟩ := barycentricChart_exists T hT
    let value : Space →ᵃ[ℝ] ℝ :=
      (LinearMap.proj (0 : Fin 3)).toAffineMap.comp C.coord - AffineMap.const ℝ Space 1
    have val (x : Space) : value x=C.coord x 0-1 := rfl
    have havalue : value a=0 := by rw [val,← hT0,C.vertex]; simp
    have hbvalue : value b<0 := by
      have hp := (C.positive_iff_intrinsicInterior hbplane).mpr hbT
      have hh := (C.reconstruct b hbplane).1
      simp only [Fin.sum_univ_three] at hh
      rw [val]
      linarith [hp 1,hp 2]
    let R := insert s S
    have hSR : S ⊆ R := Finset.subset_insert _ _
    have hRB (x : Space) (hx : x ∈ R) : x ∈ B.carrier := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hsB
      · exact hSB x hx
    obtain ⟨u,hu,v,hv,w,hup,hvn,hmax,hwseg,hwheight,hwvalue,hwformula,hwzero⟩ :=
      finite_affine_section S R hSR weight a b f value hw hsum hpoint
        (hzero a haA) havalue (subset_convexHull ℝ _ hbS) hfb hbvalue
        ⟨s,Finset.mem_insert_self _ _,hs⟩
    have hwplane : w ∈ affineSpan ℝ (range T) := zero_mem hwheight
    have hwout : w ∉ convexHull ℝ (range T) := by
      intro hm
      have hn := C.nonneg_of_mem_convexHull hm
      have hh := (C.reconstruct w hwplane).1
      simp only [Fin.sum_univ_three] at hh
      rw [val] at hwvalue
      linarith [hn 1,hn 2]
    rcases lt_or_eq_of_le hvn with hvneg | hvzero
    · exact (inscribed_hopf_vertex_section b u v w T hbB (hRB u hu) (hSB v hv) hTA hT hbT
        (openBase_of_opposite_height f u v w hup hvneg hwheight hwseg) hwplane hwout
        (nonzero_height hup.ne')).symm
    · have hwv := hwzero hvzero
      exact (inscribed_hopf_edge_vertex_section v s t q T (hSB v hv) hsB htB hTA hT hqin hq
        (hwv ▸ hwplane) (hwv ▸ hwout) (nonzero_height hs.ne')).symm

end
end Trefoil.Hopf


/- Source module: HopfTetrahedronFaces -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem inOpenBase_symm {a b p : Space} (h : inOpenBase a b p) : inOpenBase b a p := by
  obtain ⟨t,ht0,ht1,he⟩ := h
  refine ⟨1-t,by linarith,by linarith,?_⟩
  rw [he]; module

theorem open_chord_avoids_anchor (a r b p : Space)
    (hr : r ∉ affineLine a (b-a)) (hp : inOpenBase a r p) : p≠b := by
  obtain ⟨t,ht0,ht1,he⟩ := hp
  intro hpb
  have hid : t • (r-a)=b-a := by rw [← hpb,he]; module
  apply hr
  refine ⟨t⁻¹,?_⟩
  dsimp only
  rw [← hid,smul_smul,inv_mul_cancel₀ ht0.ne',one_smul]
  module

theorem triangle_boundary_anchor_edge (V : Fin 3 → Space) (C : BarycentricChart V) (p : Space)
    (hp : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range V)))
    (hp0 : 0<C.coord p 0) (hne : p≠V 0) :
    ∃ j : Fin 3, j≠0 ∧ inOpenBase (V 0) (V j) p := by
  have hall (i : Fin 3) : p≠V i := by
    fin_cases i
    · exact hne
    · intro he; rw [he,C.vertex] at hp0; simpa using hp0
    · intro he; rw [he,C.vertex] at hp0; simpa using hp0
  rcases triangle_boundary_open_edge V C hp hall with h | h | h
  · obtain ⟨t,ht0,ht1,he⟩ := h
    have hh := C.coord.apply_lineMap (V 1) (V 2) t
    have hcoords : C.coord p=(1-t) • C.coord (V 1)+t • C.coord (V 2) := by
      rw [he]; simpa only [AffineMap.lineMap_apply_module] using hh
    rw [hcoords,C.vertex,C.vertex] at hp0
    simpa using hp0
  · exact ⟨2,by decide,h⟩
  · exact ⟨1,by decide,h⟩

def restrictFace (k : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun w i := w (k.succAbove i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem tetrahedron_face_chart (V : Fin 4 → Space) (C : BarycentricChart V) (k : Fin 4) :
    ∃ D : BarycentricChart (V ∘ k.succAbove),
      ∀ x i, D.coord x i=C.coord x (k.succAbove i) := by
  let f := (restrictFace k).toAffineMap.comp C.coord
  have hv (i : Fin 3) : f ((V ∘ k.succAbove) i)=Pi.single i (1 : ℝ) := by
    ext j
    change C.coord (V (k.succAbove i)) (k.succAbove j)=((Pi.single i (1 : ℝ)) : Fin 3 → ℝ) j
    rw [C.vertex]
    simp only [Pi.single_apply]
    by_cases he : j=i
    · subst j; simp
    · simp [he,Fin.succAbove_right_injective.ne he]
  obtain ⟨D,hD⟩ := barycentricChart_of_vertices (V ∘ k.succAbove) f hv
  exact ⟨D,fun x i => by rw [hD]; rfl⟩

theorem tetrahedron_affine_span (V : Fin 4 → Space) (hV : AffineIndependent ℝ V) :
    affineSpan ℝ (range V)=⊤ :=
  (hV.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [Space])

theorem tetrahedron_face_span (V : Fin 4 → Space) (C : BarycentricChart V) (k : Fin 4)
    (x : Space) : x ∈ affineSpan ℝ (range (V ∘ k.succAbove)) ↔ C.coord x k=0 := by
  constructor
  · intro hx
    let f := (LinearMap.proj k).toAffineMap.comp C.coord
    exact affine_zero_on_span f (by
      rintro y ⟨i,rfl⟩
      change C.coord (V (k.succAbove i)) k=0
      rw [C.vertex]
      simp [Pi.single_apply,Fin.ne_succAbove]) hx
  · intro hx
    have hspan : x ∈ affineSpan ℝ (range V) := by rw [tetrahedron_affine_span V C.independent]; trivial
    obtain ⟨hs,hp⟩ := C.reconstruct x hspan
    rw [Fin.sum_univ_succAbove _ k,hx,zero_add] at hs
    rw [Fin.sum_univ_succAbove _ k,hx,zero_smul,zero_add] at hp
    have hm := affineCombination_mem_affineSpan (s := Finset.univ) hs (V ∘ k.succAbove)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hm
    change (∑ i : Fin 3, C.coord x (k.succAbove i) • V (k.succAbove i)) ∈ _ at hm
    rwa [hp] at hm

theorem inscribed_hopf_adjacent_section {S T : Set Space} (a u v p q : Space) (B : Fin 3 → Space)
    (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hBT : ∀ i, B i ∈ T)
    (hB : AffineIndependent ℝ B)
    (hin : p ∈ intrinsicInterior ℝ (convexHull ℝ (range B)))
    (hp : inOpenBase a u p)
    (hq : ∃ s : ℝ, 0<s ∧ s≤1 ∧ q=(1-s) • u+s • v)
    (hqplane : q ∈ affineSpan ℝ (range B)) (hout : q ∉ convexHull ℝ (range B))
    (huheight : triangleHeight (B 0) (B 1) (B 2) u≠0) :
    InscribedHopfTriangles S T := by
  let R : Fin 3 → Space := ![a,u,v]
  have pmem : p ∈ convexHull ℝ (range R) := by
    obtain ⟨t,ht0,ht1,rfl⟩ := hp
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3))) (by linarith) ht0.le (by ring)
  have qmem : q ∈ convexHull ℝ (range R) := by
    obtain ⟨t,ht0,ht1,rfl⟩ := hq
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (2 : Fin 3))) (by linarith) ht0.le (by ring)
  have hpplane := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hin)
  have hne : p≠q := by intro he; exact hout (he ▸ intrinsicInterior_subset hin)
  have hR : AffineIndependent ℝ R := triangle_independent_of_section R
    (triangleHeight (B 0) (B 1) (B 2)) p q (convexHull_subset_affineSpan (𝕜 := ℝ) _ pmem)
    (convexHull_subset_affineSpan (𝕜 := ℝ) _ qmem) (triangle_height_zero_of_span B hpplane)
    (triangle_height_zero_of_span B hqplane) hne 1 huheight
  exact inscribed_hopf_of_section R B (by intro i; fin_cases i <;> assumption) hBT hR hB
    p q (openBase_intrinsicFrontier hR hp) hin hqplane hout (adjacent_edges_open_section a u v p q hp hq) 1 huheight

end
end Trefoil.Hopf


/- Source module: HopfTetrahedronSection -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem positive_base_weight_of_zero_height (f : Space →ᵃ[ℝ] ℝ) (u v w : Space)
    (hu : f u≠0) (hw : f w=0) (hseg : w ∈ segment ℝ u v) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧ w=(1-t) • u+t • v := by
  obtain ⟨α,β,ha,hb,hs,he⟩ := hseg
  have hf : α*f u+β*f v=0 := by rw [← affine_apply_blend f u v α β hs,he,hw]
  have hb0 : 0<β := by
    by_contra! hn
    have hz : β=0 := le_antisymm hn hb
    have hα : α=1 := by linarith
    rw [hz,hα,one_mul,zero_mul,add_zero] at hf
    exact hu hf
  refine ⟨β,hb0,by linarith,?_⟩
  rw [← show α=1-β by linarith]
  exact he.symm

theorem spatial_face_boundary_hopf (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (hspanA : affineSpan ℝ A.carrier=⊤) (hspanB : affineSpan ℝ B.carrier=⊤)
    (a b x p : Space) (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) (hx : x ∈ A.carrier)
    (haB : a ∈ intrinsicInterior ℝ (convexHull ℝ B.carrier))
    (hbA : b ∈ intrinsicInterior ℝ (convexHull ℝ A.carrier))
    (hxline : x ∉ affineLine a (b-a)) (hp : inOpenBase a x p)
    (F : Fin 3 → Space) (C : BarycentricChart F) (hF0 : F 0=b) (hFB : ∀ i, F i ∈ B.carrier)
    (hpF : p ∈ intrinsicFrontier ℝ (convexHull ℝ (range F))) (hp0 : 0<C.coord p 0) :
    InscribedHopfTriangles A.carrier B.carrier := by
  have hpne : p≠F 0 := by rw [hF0]; exact open_chord_avoids_anchor a x b p hxline hp
  obtain ⟨j,hj,mu,hm0,hm1,hmu⟩ := triangle_boundary_anchor_edge F C p hpF hp0 hpne
  obtain ⟨lam,hl0,hl1,hlam⟩ := hp
  have heq : a+lam • (x-a)=b+mu • (F j-b) := by
    rw [hF0] at hmu
    calc
      a+lam • (x-a)=p := by rw [hlam]; module
      _ = _ := by rw [hmu]; module
  exact spatial_anchors_crossing_hopf A B apart nonsplit hspanA hspanB a x b (F j)
    ha hx hb (hFB j) haB hbA hxline lam mu hl0 hl1 hm0 hm1 heq

/-- The interior-face branch of the tetrahedron reduction, including all
three locations of the second section point. -/
theorem spatial_face_interior_hopf (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (hspanA : affineSpan ℝ A.carrier=⊤) (hspanB : affineSpan ℝ B.carrier=⊤)
    (a b r c : Space) (ha : a ∈ A.carrier) (hb : b ∈ B.carrier)
    (haB : a ∈ intrinsicInterior ℝ (convexHull ℝ B.carrier))
    (hbA : b ∈ intrinsicInterior ℝ (convexHull ℝ A.carrier))
    (S : Finset Space) (weight : Space → ℝ) (haS : a ∈ S) (hrS : r ∈ S)
    (hSA : ∀ x ∈ S, x ∈ A.carrier)
    (havoid : ∀ x ∈ S, x≠a → x ∉ affineLine a (b-a))
    (hw : ∀ x ∈ S, 0<weight x) (hsum : ∑ x ∈ S, weight x=1)
    (hpoint : ∑ x ∈ S, weight x • x=b)
    (F : Fin 3 → Space) (C : BarycentricChart F) (hF0 : F 0=b) (hFB : ∀ i, F i ∈ B.carrier)
    (f : Space →ᵃ[ℝ] ℝ) (hplane : ∀ x, x ∈ affineSpan ℝ (range F) ↔ f x=0)
    (haf : f a<0) (hrf : 0<f r) (ha0 : 0<C.coord a 0) (ha1 : C.coord a 0<1)
    (hr0 : 1<C.coord r 0) (hc : inOpenBase a r c)
    (hcF : c ∈ intrinsicInterior ℝ (convexHull ℝ (range F))) :
    InscribedHopfTriangles A.carrier B.carrier := by
  classical
  have hF := C.independent
  let value : Space →ᵃ[ℝ] ℝ :=
    (LinearMap.proj (0 : Fin 3)).toAffineMap.comp C.coord - AffineMap.const ℝ Space 1
  have val (x : Space) : value x=C.coord x 0-1 := rfl
  have hbf : f b=0 := (hplane b).mp (hF0 ▸ subset_affineSpan ℝ _ (mem_range_self (0 : Fin 3)))
  have hbvalue : value b=0 := by rw [val,← hF0,C.vertex]; simp
  have hcspan := convexHull_subset_affineSpan (𝕜 := ℝ) _ (intrinsicInterior_subset hcF)
  have hcf : f c=0 := (hplane c).mp hcspan
  have hcvalue : value c<0 := by
    have hpos := (C.positive_iff_intrinsicInterior hcspan).mpr hcF
    have hs := (C.reconstruct c hcspan).1
    simp only [Fin.sum_univ_three] at hs
    rw [val]; linarith [hpos 1,hpos 2]
  have hcHull : c ∈ convexHull ℝ (S : Set Space) := by
    obtain ⟨t,ht0,ht1,rfl⟩ := hc
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ haS) (subset_convexHull ℝ _ hrS)
      (by linarith) ht0.le (by ring)
  obtain ⟨u,hu,v,hv,w,hup,hvn,hmax,hwseg,hwheight,hwvalue,hwformula,hwzero⟩ :=
    finite_affine_section S S (by rfl) weight b c f value hw hsum hpoint
      hbf hbvalue hcHull hcf hcvalue ⟨r,hrS,hrf⟩
  have huvalue : 0<value u := by
    have hrvalue : 0<value r := by rw [val]; linarith
    have hratio : 0<value u/f u := (div_pos hrvalue hrf).trans_le (hmax r hrS hrf)
    exact (div_pos_iff_of_pos_right hup).mp hratio
  have hu0 : 1<C.coord u 0 := by rw [val] at huvalue; linarith
  have hune : u≠a := by intro he; rw [he] at hu0; linarith
  have huline := havoid u hu hune
  have hwplane : w ∈ affineSpan ℝ (range F) := (hplane w).mpr hwheight
  have hwout : w ∉ convexHull ℝ (range F) := by
    intro hm
    have hn := C.nonneg_of_mem_convexHull hm
    have hs := (C.reconstruct w hwplane).1
    simp only [Fin.sum_univ_three] at hs
    rw [val] at hwvalue
    linarith [hn 1,hn 2]
  obtain ⟨d,hd,hdf⟩ := height_chord_cut (-f) a u (by simpa using neg_pos.mpr haf)
    (by simpa using neg_neg_of_pos hup)
  have hd0 : f d=0 := neg_eq_zero.mp hdf
  have hdplane : d ∈ affineSpan ℝ (range F) := (hplane d).mpr hd0
  have hdcoord : 0<C.coord d 0 := by
    obtain ⟨t,ht0,ht1,he⟩ := hd
    have hh := C.coord.apply_lineMap a u t
    have heq : C.coord d=(1-t) • C.coord a+t • C.coord u := by
      rw [he]; simpa only [AffineMap.lineMap_apply_module] using hh
    rw [heq]
    change 0<(1-t)*C.coord a 0+t*C.coord u 0
    exact add_pos (mul_pos (by linarith) ha0) (mul_pos ht0 (by linarith))
  have hnheight {x : Space} (hx : f x≠0) : triangleHeight (F 0) (F 1) (F 2) x≠0 := by
    intro hz
    exact hx ((hplane x).mp (triangle_span_of_height_zero F hF hz))
  by_cases hdin : d ∈ intrinsicInterior ℝ (convexHull ℝ (range F))
  · exact inscribed_hopf_adjacent_section a u v d w F ha (hSA u hu) (hSA v hv) hFB hF hdin hd
      (positive_base_weight_of_zero_height f u v w hup.ne' hwheight hwseg) hwplane hwout (hnheight hup.ne')
  · by_cases hdout : d ∉ convexHull ℝ (range F)
    · have hd' : ∃ t : ℝ, 0<t ∧ t≤1 ∧ d=(1-t) • a+t • u := by
        obtain ⟨t,ht0,ht1,he⟩ := hd
        exact ⟨t,ht0,ht1.le,he⟩
      exact inscribed_hopf_adjacent_section r a u c d F (hSA r hrS) ha (hSA u hu) hFB hF hcF
        (inOpenBase_symm hc) hd' hdplane hdout (hnheight haf.ne)
    · have hdboundary : d ∈ intrinsicFrontier ℝ (convexHull ℝ (range F)) := by
        rw [← intrinsicClosure_sdiff_intrinsicInterior,intrinsicClosure_eq_closure,
          ((finite_range F).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]
        exact ⟨not_not.mp hdout,hdin⟩
      exact spatial_face_boundary_hopf A B apart nonsplit hspanA hspanB a b u d ha hb (hSA u hu)
        haB hbA huline hd F C hF0 hFB hdboundary hdcoord

end
end Trefoil.Hopf


/- Source module: HopfSpatialTetrahedron -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

/-- Complete global blue-tetrahedron case. The first face exit is chosen by
the positive-coordinate pivot, and both its edge and face-interior alternatives
are resolved using original source vertices. -/
theorem spatial_blue_tetrahedron_hopf (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier) (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier)
    (hspanA : affineSpan ℝ A.carrier=⊤) (hspanB : affineSpan ℝ B.carrier=⊤)
    (a b : Space) (ha : a ∈ A.carrier) (hb : b ∈ B.carrier)
    (haB : a ∈ intrinsicInterior ℝ (convexHull ℝ B.carrier))
    (hbA : b ∈ intrinsicInterior ℝ (convexHull ℝ A.carrier))
    (V : Fin 4 → Space) (hV0 : V 0=b) (hVB : ∀ i, V i ∈ B.carrier)
    (hV : AffineIndependent ℝ V)
    (haV : a ∈ intrinsicInterior ℝ (convexHull ℝ (range V))) :
    InscribedHopfTriangles A.carrier B.carrier := by
  classical
  have hba : b≠a := by intro he; exact Set.disjoint_left.mp apart ha (he ▸ hb)
  obtain ⟨S,weight,haS,hSA,havoid,hw,hsum,hpoint⟩ := A.anchored_finite_support ha hbA hba
  obtain ⟨C⟩ := barycentricChart_exists V hV
  have spanAll (x : Space) : x ∈ affineSpan ℝ (range V) := by
    rw [tetrahedron_affine_span V hV]; trivial
  have haPos := (C.positive_iff_intrinsicInterior (spanAll a)).mpr haV
  have haSum := (C.reconstruct a (spanAll a)).1
  have haLess : C.coord a 0<1 := by
    simp only [Fin.sum_univ_four] at haSum
    linarith [haPos 1,haPos 2,haPos 3]
  let value : Space →ᵃ[ℝ] ℝ :=
    (LinearMap.proj (0 : Fin 4)).toAffineMap.comp C.coord - AffineMap.const ℝ Space 1
  have val (x : Space) : value x=C.coord x 0-1 := rfl
  have hbvalue : value b=0 := by rw [val,← hV0,C.vertex]; simp
  have hasum : ∑ x ∈ S, weight x*value x=0 := by
    rw [← affine_apply_weighted_sum S weight (fun x => x) value hsum,hpoint,hbvalue]
  have haNeg : weight a*value a<0 := mul_neg_of_pos_of_neg (hw a haS) (by rw [val]; linarith)
  obtain ⟨r,hrS,hrprod⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
    (fun x => weight x*value x) hasum ⟨a,haS,haNeg.ne⟩
  have hr0 : 1<C.coord r 0 := by
    have hv := (mul_pos_iff_of_pos_left (hw r hrS)).mp hrprod
    rw [val] at hv
    linarith
  have hrne : r≠a := by intro he; rw [he] at hr0; linarith
  have hrline := havoid r hrS hrne
  have hrSum := (C.reconstruct r (spanAll r)).1
  have hrNeg : ∃ j : Fin 3, C.coord r j.succ<0 := by
    by_contra! hn
    have h1 := hn 0
    have h2 := hn 1
    have h3 := hn 2
    simp only [Fin.sum_univ_four] at hrSum
    change 0≤C.coord r 1 at h1
    change 0≤C.coord r 2 at h2
    change 0≤C.coord r 3 at h3
    linarith
  obtain ⟨tau,j,ht0,ht1,hnn,hzero,hrj⟩ := first_boundary_coordinates
    (fun i : Fin 3 => C.coord a i.succ) (fun i : Fin 3 => C.coord r i.succ)
    (fun i => haPos i.succ) hrNeg
  let k := j.succ
  have hk0 : k≠0 := Fin.succ_ne_zero j
  let c := (1-tau) • a+tau • r
  have hc : inOpenBase a r c := ⟨tau,ht0,ht1,rfl⟩
  have hcc : C.coord c=(1-tau) • C.coord a+tau • C.coord r := by
    simpa only [c,AffineMap.lineMap_apply_module] using C.coord.apply_lineMap a r tau
  have hck : C.coord c k=0 := by
    rw [hcc]
    exact hzero
  have hckpos : 0<C.coord c 0 := by
    rw [hcc]
    change 0<(1-tau)*C.coord a 0+tau*C.coord r 0
    exact add_pos (mul_pos (by linarith) (haPos 0)) (mul_pos ht0 (by linarith))
  have hcNonneg (i : Fin 4) : 0≤C.coord c i := by
    fin_cases i
    · exact hckpos.le
    · rw [hcc]; exact hnn 0
    · rw [hcc]; exact hnn 1
    · rw [hcc]; exact hnn 2
  let F := V ∘ k.succAbove
  obtain ⟨D,hD⟩ := tetrahedron_face_chart V C k
  have same0 (x : Space) : D.coord x 0=C.coord x 0 := by
    rw [hD,Fin.succAbove_ne_zero_zero hk0]
  have hF0 : F 0=b := by simp [F,Function.comp_def,Fin.succAbove_ne_zero_zero hk0,hV0]
  have hFB (i : Fin 3) : F i ∈ B.carrier := hVB (k.succAbove i)
  let f : Space →ᵃ[ℝ] ℝ := -((LinearMap.proj k).toAffineMap.comp C.coord)
  have feval (x : Space) : f x= -C.coord x k := rfl
  have hplane (x : Space) : x ∈ affineSpan ℝ (range F) ↔ f x=0 := by
    rw [tetrahedron_face_span V C k x,feval,neg_eq_zero]
  have hcspan : c ∈ affineSpan ℝ (range F) := (tetrahedron_face_span V C k c).mpr hck
  have hcHull : c ∈ convexHull ℝ (range F) := (D.mem_convexHull_iff hcspan).mpr
    (fun i => by rw [hD]; exact hcNonneg _)
  have hc0 : 0<D.coord c 0 := by rw [same0]; exact hckpos
  by_cases hcInterior : c ∈ intrinsicInterior ℝ (convexHull ℝ (range F))
  · exact spatial_face_interior_hopf A B apart nonsplit hspanA hspanB a b r c ha hb haB hbA
      S weight haS hrS hSA havoid hw hsum hpoint F D hF0 hFB f hplane
      (by rw [feval]; exact neg_neg_of_pos (haPos k))
      (by rw [feval]; exact neg_pos.mpr hrj)
      (by rw [same0]; exact haPos 0) (by rw [same0]; exact haLess)
      (by rw [same0]; exact hr0) hc hcInterior
  · have hcBoundary : c ∈ intrinsicFrontier ℝ (convexHull ℝ (range F)) := by
      rw [← intrinsicClosure_sdiff_intrinsicInterior,intrinsicClosure_eq_closure,
        ((finite_range F).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]
      exact ⟨hcHull,hcInterior⟩
    exact spatial_face_boundary_hopf A B apart nonsplit hspanA hspanB a b r c ha hb (hSA r hrS)
      haB hbA hrline hc F D hF0 hFB hcBoundary hc0

end
end Trefoil.Hopf


/- Source module: HopfContinuousTheorem -/
namespace Trefoil.Hopf
open Set Filter Topology
noncomputable section

theorem ContinuousRing.spatial_or_planar (K : ContinuousRing) :
    affineSpan ℝ K.carrier=⊤ ∨ Module.finrank ℝ (vectorSpan ℝ K.carrier)≤2 := by
  by_cases hp : Module.finrank ℝ (vectorSpan ℝ K.carrier)≤2
  · exact Or.inr hp
  · left
    have hle : Module.finrank ℝ (vectorSpan ℝ K.carrier)≤3 := by
      simpa [Space] using (Submodule.finrank_le (vectorSpan ℝ K.carrier))
    have hdim : Module.finrank ℝ (vectorSpan ℝ K.carrier)=Module.finrank ℝ Space := by
      calc
        Module.finrank ℝ (vectorSpan ℝ K.carrier)=3 := by omega
        _ = Module.finrank ℝ Space := by simp [Space]
    have htop : vectorSpan ℝ K.carrier=⊤ := Submodule.eq_top_of_finrank_eq hdim
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty
      (K.nonempty.mono (subset_affineSpan ℝ K.carrier))).mp
    simpa only [direction_affineSpan] using htop

/-- The full continuous Hopf-triangle existence theorem. The only hypotheses
are disjointness and the absence of an embedded sphere separating the two
continuous embedded circles. All local and global geometric cases are proved. -/
theorem continuous_hopf_triangles (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier)
    (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier) :
    InscribedHopfTriangles A.carrier B.carrier := by
  rcases A.spatial_or_planar with hspanA | hplanarA
  · rcases B.spatial_or_planar with hspanB | hplanarB
    · obtain ⟨⟨b,hbB,hbA⟩,a,haA,haB⟩ := continuousRing_mutual_hull_interiors A B apart nonsplit
      have hab : a≠b := by intro he; exact Set.disjoint_left.mp apart haA (he ▸ hbB)
      obtain ⟨n,hn,hdim,V,hV0,hVB,havoid,hV,haV⟩ := B.anchored_triangle_or_tetrahedron hbB haB hab
      rcases hn with hn | hn
      · subst n
        exact spatial_blue_triangle_hopf A B apart nonsplit hspanA hspanB a b haA hbB haB hbA
          V hV0 hVB hV haV
      · subst n
        exact spatial_blue_tetrahedron_hopf A B apart nonsplit hspanA hspanB a b haA hbB haB hbA
          V hV0 hVB hV haV
    · exact (continuous_nonsplit_planar_hopf B A apart.symm
        (fun h => nonsplit (embeddedSphereSeparates_symm h)) hplanarB).symm
  · exact continuous_nonsplit_planar_hopf A B apart nonsplit hplanarA

/-- Expanded six-source-point form. Each component contributes three distinct
source parameters and three noncollinear spatial vertices; the two sets of
vertices are disjoint and their actual triangle-boundary union is ambient
isotopic to the fixed standard Hopf link. -/
theorem continuous_hopf_six_points (A B : ContinuousRing)
    (apart : Disjoint A.carrier B.carrier)
    (nonsplit : ¬EmbeddedSphereSeparates A.carrier B.carrier) :
    ∃ tR tB : Fin 3 → SourceCircle,
      Function.Injective tR ∧ Function.Injective tB ∧
      (∀ i j, A.curve (tR i)≠B.curve (tB j)) ∧
      AffineIndependent ℝ (A.curve ∘ tR) ∧ AffineIndependent ℝ (B.curve ∘ tB) ∧
      AmbientIsotopic
        (intrinsicFrontier ℝ (convexHull ℝ (range (A.curve ∘ tR))) ∪
         intrinsicFrontier ℝ (convexHull ℝ (range (B.curve ∘ tB)))) standardHopf := by
  classical
  obtain ⟨R,P,hR,hP,hiR,hiP,hh⟩ := continuous_hopf_triangles A B apart nonsplit
  choose tR htR using hR
  choose tB htB using hP
  have eR : A.curve ∘ tR=R := funext htR
  have eB : B.curve ∘ tB=P := funext htB
  have injR : Function.Injective tR := by
    intro i j hij
    apply hiR.injective
    rw [← htR i,← htR j,hij]
  have injB : Function.Injective tB := by
    intro i j hij
    apply hiP.injective
    rw [← htB i,← htB j,hij]
  refine ⟨tR,tB,injR,injB,?_,by rwa [eR],by rwa [eB],by rwa [eR,eB]⟩
  intro i j he
  exact Set.disjoint_left.mp apart ⟨tR i,rfl⟩ (he ▸ (show B.curve (tB j) ∈ B.carrier from ⟨tB j,rfl⟩))

/-- Direct interface for embedded parametrizations. No analyticity,
differentiability, finite-type invariant, or preselected simplex is assumed. -/
theorem continuous_embeddings_hopf (f g : SourceCircle → Space)
    (hf : IsEmbedding f) (hg : IsEmbedding g) (apart : Disjoint (range f) (range g))
    (nonsplit : ¬EmbeddedSphereSeparates (range f) (range g)) :
    ∃ tR tB : Fin 3 → SourceCircle,
      Function.Injective tR ∧ Function.Injective tB ∧
      (∀ i j, f (tR i)≠g (tB j)) ∧
      AffineIndependent ℝ (f ∘ tR) ∧ AffineIndependent ℝ (g ∘ tB) ∧
      AmbientIsotopic
        (intrinsicFrontier ℝ (convexHull ℝ (range (f ∘ tR))) ∪
         intrinsicFrontier ℝ (convexHull ℝ (range (g ∘ tB)))) standardHopf :=
  continuous_hopf_six_points ⟨f,hf⟩ ⟨g,hg⟩ apart nonsplit

end
end Trefoil.Hopf
