module

public import KnotRemanence.DescendingLiftIsotopy
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section
namespace KnotRemanence

open Set Filter Topology
noncomputable section

def cutPlaneSquare (p : PullSpace) : ℝ := p 0 ^ 2 + p 1 ^ 2

def cutSpaceSquare (p : PullSpace) : ℝ := cutPlaneSquare p + p 2 ^ 2

/-- Match planar inversion on a cone about the horizontal plane. Away
from that cone the denominator stays a positive homogeneous function. -/
def cutDenominator (C : ℝ) (p : PullSpace) : ℝ :=
  max (cutPlaneSquare p) (cutSpaceSquare p / (1+C^2))

def cutReflect (p : PullSpace) : PullSpace := pullPoint (-p 0) (p 1) (p 2)

def cutInversion (C : ℝ) (p : PullSpace) : PullSpace :=
  (cutDenominator C p)⁻¹ • cutReflect p

theorem cutSpaceSquare_pos {p : PullSpace} (hp : p ≠ 0) : 0 < cutSpaceSquare p := by
  by_contra! h
  unfold cutSpaceSquare cutPlaneSquare at h
  have h₀ : p 0 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]
  have h₁ : p 1 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]
  have h₂ : p 2 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]
  exact hp (by funext i; fin_cases i <;> assumption)

theorem cutDenominator_pos (C : ℝ) {p : PullSpace} (hp : p ≠ 0) : 0 < cutDenominator C p :=
  (div_pos (cutSpaceSquare_pos hp) (by positivity)).trans_le (le_max_right _ _)

theorem cutDenominator_continuous (C : ℝ) : Continuous (cutDenominator C) := by
  have h (i : Fin 3) : Continuous (fun p : PullSpace => p i ^ 2) := (continuous_apply i).pow _
  exact ((h 0).add (h 1)).max ((((h 0).add (h 1)).add (h 2)).div_const _)

theorem cutInversion_continuousOn (C : ℝ) :
    ContinuousOn (cutInversion C) ({0}ᶜ : Set PullSpace) := by
  change ContinuousOn (fun p => (cutDenominator C p)⁻¹ • cutReflect p) _
  refine ((cutDenominator_continuous C).continuousOn.inv₀
    (fun p hp => (cutDenominator_pos C (show p ≠ 0 from hp)).ne')).smul ?_
  apply Continuous.continuousOn
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 0).neg
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem cutReflect_involutive : Function.Involutive cutReflect := by
  intro p
  funext i
  fin_cases i
  · change -(-p 0) = p 0
    exact neg_neg _
  · rfl
  · rfl

theorem cutReflect_smul (t : ℝ) (p : PullSpace) : cutReflect (t • p) = t • cutReflect p := by
  funext i
  fin_cases i
  · change -(t*p 0) = t * -p 0
    ring
  · rfl
  · rfl

theorem cutDenominator_smul_reflect (C t : ℝ) (p : PullSpace) :
    cutDenominator C (t • cutReflect p) = t^2 * cutDenominator C p := by
  have h₀ : (t • cutReflect p) 0 = -(t*p 0) := by
    change t * -p 0 = -(t*p 0)
    ring
  have h₁ : (t • cutReflect p) 1 = t*p 1 := rfl
  have h₂ : (t • cutReflect p) 2 = t*p 2 := rfl
  have hP : cutPlaneSquare (t • cutReflect p) = t^2 * cutPlaneSquare p := by
    unfold cutPlaneSquare
    rw [h₀,h₁]
    ring
  have hS : cutSpaceSquare (t • cutReflect p) = t^2 * cutSpaceSquare p := by
    unfold cutSpaceSquare
    rw [hP,h₂]
    ring
  unfold cutDenominator
  rw [hP,hS,mul_div_assoc,mul_max_of_nonneg _ _ (sq_nonneg t)]

theorem cutInversion_involutive (C : ℝ) : Function.Involutive (cutInversion C) := by
  intro p
  by_cases hp : p = 0
  · subst p
    have hz : cutInversion C 0 = 0 := by funext i; fin_cases i <;> simp [cutInversion,cutReflect]
    rw [hz,hz]
  have hd := (cutDenominator_pos C hp).ne'
  unfold cutInversion
  rw [cutDenominator_smul_reflect,cutReflect_smul,cutReflect_involutive,smul_smul]
  have h : ((cutDenominator C p)⁻¹ ^ 2 * cutDenominator C p)⁻¹ *
      (cutDenominator C p)⁻¹ = 1 := by field_simp
  rw [h,one_smul]

theorem cutDenominator_eq_plane (C : ℝ) {p : PullSpace}
    (h : p 2 ^ 2 ≤ C^2 * cutPlaneSquare p) :
    cutDenominator C p = cutPlaneSquare p := by
  apply max_eq_left
  apply (div_le_iff₀ (show 0 < 1+C^2 by positivity)).mpr
  unfold cutSpaceSquare
  nlinarith only [h]

def cutPlanarMap (x : ProjectionPlane) : ProjectionPlane :=
  (-x.1 / (x.1^2+x.2^2), x.2 / (x.1^2+x.2^2))

theorem cutPlanarMap_involutive : Function.Involutive cutPlanarMap := by
  rintro ⟨x,y⟩
  by_cases h : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    simp [hx,hy,cutPlanarMap]
  · apply Prod.ext
    · change -(-x / (x^2+y^2)) / ((-x / (x^2+y^2))^2+(y / (x^2+y^2))^2) = x
      have h' : (-x / (x^2+y^2))^2+(y / (x^2+y^2))^2 = (x^2+y^2)⁻¹ := by
        field_simp
      rw [h']
      field_simp
    · change (y / (x^2+y^2)) / ((-x / (x^2+y^2))^2+(y / (x^2+y^2))^2) = y
      have h' : (-x / (x^2+y^2))^2+(y / (x^2+y^2))^2 = (x^2+y^2)⁻¹ := by
        field_simp
      rw [h']
      field_simp

theorem cutInversion_projects (C : ℝ) {p : PullSpace} (h : p 2 ^ 2 ≤ C^2 * cutPlaneSquare p) :
    pullProjection (cutInversion C p) = cutPlanarMap (pullProjection p) := by
  have he := cutDenominator_eq_plane C h
  apply Prod.ext
  · change (cutDenominator C p)⁻¹ * (-p 0) = -p 0 / cutPlaneSquare p
    rw [he,div_eq_mul_inv,mul_comm]
  · change (cutDenominator C p)⁻¹ * p 1 = p 1 / cutPlaneSquare p
    rw [he,div_eq_mul_inv,mul_comm]

/-- All projected crossing pairs survive the cut, in both directions. -/
theorem cutInversion_same_projected_pairs (C : ℝ) {p q : PullSpace}
    (hp : p 2 ^ 2 ≤ C^2 * cutPlaneSquare p)
    (hq : q 2 ^ 2 ≤ C^2 * cutPlaneSquare q) :
    pullProjection (cutInversion C p) = pullProjection (cutInversion C q) ↔
      pullProjection p = pullProjection q := by
  rw [cutInversion_projects C hp,cutInversion_projects C hq]
  exact cutPlanarMap_involutive.injective.eq_iff

/-- At a crossing, the shared positive denominator preserves which
strand is above the other. -/
theorem cutInversion_preserves_height_order (C : ℝ) {p q : PullSpace}
    (hp : p 2 ^ 2 ≤ C^2 * cutPlaneSquare p)
    (hq : q 2 ^ 2 ≤ C^2 * cutPlaneSquare q)
    (he : pullProjection p = pullProjection q) (hpos : 0 < cutPlaneSquare p) :
    cutInversion C p 2 < cutInversion C q 2 ↔ p 2 < q 2 := by
  have hplane : cutPlaneSquare p = cutPlaneSquare q := by
    have h₀ : p 0 = q 0 := congrArg Prod.fst he
    have h₁ : p 1 = q 1 := congrArg Prod.snd he
    simp [cutPlaneSquare,h₀,h₁]
  change (cutDenominator C p)⁻¹ * p 2 < (cutDenominator C q)⁻¹ * q 2 ↔ _
  rw [cutDenominator_eq_plane C hp,cutDenominator_eq_plane C hq,← hplane]
  exact mul_lt_mul_iff_right₀ (inv_pos.mpr hpos)

theorem cutInversion_on_axis (C x : ℝ) :
    cutInversion C (pullPoint x 0 0) = pullPoint (-x⁻¹) 0 0 := by
  have he := cutDenominator_eq_plane C (p := pullPoint x 0 0) (by
    change 0^2 ≤ C^2 * (x^2+0^2)
    nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg x)])
  have hs : cutPlaneSquare (pullPoint x 0 0) = x^2 := by
    change x^2+0^2 = x^2
    ring
  unfold cutInversion
  rw [he,hs]
  funext i
  fin_cases i
  · change (x^2)⁻¹ * (-x) = -x⁻¹
    by_cases h : x = 0
    · simp [h]
    · field_simp
  · change (x^2)⁻¹ * 0 = 0
    exact mul_zero _
  · change (x^2)⁻¹ * 0 = 0
    exact mul_zero _

end
end KnotRemanence
