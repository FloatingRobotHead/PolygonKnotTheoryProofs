module

public import KnotRemanence.LongCutInversion
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace KnotRemanence

open Set Filter Topology
noncomputable section

def longCutSlope (R : ℝ) : ℝ := (1/2 - R⁻¹)/R

def longCutMiddle (R t : ℝ) : ℝ := min R (max (-R) t)

def longCutClock (R t : ℝ) : ℝ :=
  (max (-t) R)⁻¹ - (max t R)⁻¹ + 1/2 + longCutSlope R * longCutMiddle R t

theorem longCutSlope_pos {R : ℝ} (hR : 2 < R) : 0 < longCutSlope R := by
  have hr : 0 < R := by linarith
  have hi : R⁻¹ < 1/2 := by
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hr).mpr (by linarith)
  exact div_pos (sub_pos.mpr hi) hr

theorem longCutClock_left {R t : ℝ} (hR : 2 < R) (h : t ≤ -R) :
    longCutClock R t = -t⁻¹ := by
  have hr : 0 < R := by linarith
  unfold longCutClock longCutMiddle longCutSlope
  rw [max_eq_left (by linarith : R ≤ -t),max_eq_right (by linarith : t ≤ R),
    max_eq_left h,min_eq_right (by linarith : -R ≤ R),inv_neg]
  field_simp
  ring

theorem longCutClock_right {R t : ℝ} (hR : 2 < R) (h : R ≤ t) :
    longCutClock R t = 1-t⁻¹ := by
  have hr : 0 < R := by linarith
  unfold longCutClock longCutMiddle longCutSlope
  rw [max_eq_right (by linarith : -t ≤ R),max_eq_left h,
    max_eq_right (by linarith : -R ≤ t),min_eq_left h]
  field_simp
  ring

theorem longCutClock_middle {R t : ℝ} (h₁ : -R ≤ t) (h₂ : t ≤ R) :
    longCutClock R t = 1/2 + longCutSlope R * t := by
  unfold longCutClock longCutMiddle
  rw [max_eq_right (by linarith : -t ≤ R),max_eq_right h₂,max_eq_right h₁,min_eq_right h₂,sub_self,zero_add]

theorem longCutClock_continuous {R : ℝ} (hR : 2 < R) : Continuous (longCutClock R) := by
  have hpos : 0 < R := by linarith
  have hl : Continuous (fun t : ℝ => (max (-t) R)⁻¹) :=
    (continuous_neg.max continuous_const).inv₀ (fun t => (hpos.trans_le (le_max_right _ _)).ne')
  have hr : Continuous (fun t : ℝ => (max t R)⁻¹) :=
    (continuous_id.max continuous_const).inv₀ (fun t => (hpos.trans_le (le_max_right _ _)).ne')
  exact ((hl.sub hr).add continuous_const).add
    ((continuous_const.min (continuous_const.max continuous_id)).const_mul _)

theorem longCutClock_strictMono {R : ℝ} (hR : 2 < R) : StrictMono (longCutClock R) := by
  have hr : 0 < R := by linarith
  have hm₁ : Monotone (fun t : ℝ => (max (-t) R)⁻¹) := by
    intro a b hab
    apply (inv_le_inv₀ (hr.trans_le (le_max_right _ _)) (hr.trans_le (le_max_right _ _))).mpr
    exact max_le_max (neg_le_neg hab) le_rfl
  have hm₂ : Monotone (fun t : ℝ => -(max t R)⁻¹) := by
    intro a b hab
    apply neg_le_neg
    exact (inv_le_inv₀ (hr.trans_le (le_max_right _ _)) (hr.trans_le (le_max_right _ _))).mpr
      (max_le_max hab le_rfl)
  have hm₃ : Monotone (fun t => longCutSlope R * longCutMiddle R t) :=
    fun _ _ h => mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (max_le_max le_rfl h)) (longCutSlope_pos hR).le
  intro a b hab
  have h₁ := hm₁ hab.le
  have h₂ := hm₂ hab.le
  have h₃ := hm₃ hab.le
  by_cases hleft : a < -R
  · have hneg : max (-b) R < max (-a) R := by
      rw [max_eq_left (by linarith : R ≤ -a)]
      exact max_lt_iff.mpr ⟨by linarith,by linarith⟩
    have h := (inv_lt_inv₀ (hr.trans_le (le_max_right _ _)) (hr.trans_le (le_max_right _ _))).mpr hneg
    unfold longCutClock
    dsimp only at h₁ h₂ h₃
    linarith
  · by_cases hright : R < b
    · have hmax : max a R < max b R := by
        rw [max_eq_left hright.le]
        exact max_lt_iff.mpr ⟨hab,hright⟩
      have h := (inv_lt_inv₀ (hr.trans_le (le_max_right _ _)) (hr.trans_le (le_max_right _ _))).mpr hmax
      unfold longCutClock
      dsimp only at h₁ h₂ h₃
      linarith
    · rw [longCutClock_middle (le_of_not_gt hleft) (hab.le.trans (le_of_not_gt hright)),
        longCutClock_middle ((le_of_not_gt hleft).trans hab.le) (le_of_not_gt hright)]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hab (longCutSlope_pos hR)) _

theorem longCutClock_mem {R : ℝ} (hR : 2 < R) (t : ℝ) : longCutClock R t ∈ Ioo 0 1 := by
  have hr : 0 < R := by linarith
  constructor
  · by_cases h : t ≤ -R
    · rw [longCutClock_left hR h]
      exact neg_pos.mpr (inv_neg''.mpr (by linarith))
    · have hz : 0 < longCutClock R (-R) := by
        rw [longCutClock_left hR le_rfl,inv_neg,neg_neg]
        exact inv_pos.mpr hr
      exact hz.trans ((longCutClock_strictMono hR) (lt_of_not_ge h))
  · by_cases h : R ≤ t
    · rw [longCutClock_right hR h]
      exact sub_lt_self _ (inv_pos.mpr (hr.trans_le h))
    · exact ((longCutClock_strictMono hR) (lt_of_not_ge h)).trans (by
        rw [longCutClock_right hR le_rfl]
        exact sub_lt_self _ (inv_pos.mpr hr))

/-- The traversal uses every parameter strictly between the two visits
to the cut, in its original order. -/
theorem longCutClock_surjective {R : ℝ} (hR : 2 < R) :
    Function.Surjective (fun t : ℝ => (⟨longCutClock R t,longCutClock_mem hR t⟩ : Ioo (0:ℝ) 1)) := by
  rintro ⟨s,hs⟩
  have hr : 0 < R := by linarith
  have hpos : 0 < s := hs.1
  have hlt : s < 1 := hs.2
  let L : ℝ := -max R s⁻¹
  let U : ℝ := max R (1-s)⁻¹
  have hL : L ≤ -R := neg_le_neg (le_max_left _ _)
  have hU : R ≤ U := le_max_left _ _
  have hsL : longCutClock R L ≤ s := by
    rw [longCutClock_left hR hL]
    change -(-max R s⁻¹)⁻¹ ≤ s
    rw [inv_neg,neg_neg]
    have hh : (max R s⁻¹)⁻¹ ≤ (s⁻¹)⁻¹ :=
      (inv_le_inv₀ (hr.trans_le (le_max_left _ _)) (inv_pos.mpr hpos)).mpr (le_max_right _ _)
    simpa only [inv_inv] using hh
  have hsU : s ≤ longCutClock R U := by
    rw [longCutClock_right hR hU]
    have hp : 0 < 1-s := sub_pos.mpr hlt
    have hi : U⁻¹ ≤ ((1-s)⁻¹)⁻¹ :=
      (inv_le_inv₀ (hr.trans_le hU) (inv_pos.mpr hp)).mpr (le_max_right _ _)
    rw [inv_inv] at hi
    linarith
  have hLU : L ≤ U := by linarith
  obtain ⟨t,_,he⟩ := intermediate_value_Icc hLU (longCutClock_continuous hR).continuousOn ⟨hsL,hsU⟩
  exact ⟨t,Subtype.ext he⟩

end
end KnotRemanence
