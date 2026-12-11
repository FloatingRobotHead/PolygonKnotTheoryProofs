import TrexagonCompat
import TrexagonDirectSamplingCore

namespace Trefoil.DirectSampling
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 8000000

def outerPositive (b c h s : ℝ) : Samples :=
  ![near 0 (s^2), star 1 h, near c (-s), near c 0, near b 1, near 1 0]

private def outerPositivePower : Minor → ℕ
  | .frame => 0
  | .early₁ => 1
  | .early₂ => 1
  | .early₃ => 0
  | .early₄ => 0
  | .late₁ => 2
  | .late₂ => 2
  | .late₃ => 0
  | .late₄ => 0
  | .cross => 3
  | .height => 1

private def outerPositiveLeading (b c h : ℝ) : Minor → ℝ
  | .frame => h-b
  | .early₁ => c-b
  | .early₂ => c-h
  | .early₃ => c*(h-b)
  | .early₄ => (1-c)*(h-b)
  | .late₁ => b*(1-c)
  | .late₂ => h*(1-c)
  | .late₃ => c*(h-b)
  | .late₄ => (1-c)*(h-b)
  | .cross => c*(1-c)
  | .height => (c-b)*(c-h)

private def outerPositiveRemainder (b c h s : ℝ) : Minor → ℝ
  | .frame => s*(b*h - h)
  | .early₁ => b*c - b + s*(b*c - c)
  | .early₂ => c*h - h
  | .early₃ => -b*c + b*h + s*(b*h - c*h)
  | .early₄ => b*c - b*h - c + h
  | .late₁ => 0
  | .late₂ => 0
  | .late₃ => s*(b*h - c*h)
  | .late₄ => 0
  | .cross => 0
  | .height => 0

private theorem outerPositive_factor (b c h : ℝ) (j : Minor) (s : ℝ) :
    1 * signedMinor (outerPositive b c h s) j =
      s^(outerPositivePower j) * (outerPositiveLeading b c h j + s * outerPositiveRemainder b c h s j) := by
  cases j
  case frame =>
    change 1 * (det4 (star 1 h) (near b 1) (near 1 0) (near 0 (s^2))) = s^0 * ((h-b) + s*(s*(b*h - h)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₁ =>
    change 1 * (-(det4 (near c (-s)) (near b 1) (near 1 0) (near 0 (s^2)))) = s^1 * ((c-b) + s*(b*c - b + s*(b*c - c)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₂ =>
    change 1 * (det4 (star 1 h) (near c (-s)) (near 1 0) (near 0 (s^2))) = s^1 * ((c-h) + s*(c*h - h))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₃ =>
    change 1 * (det4 (star 1 h) (near b 1) (near c (-s)) (near 0 (s^2))) = s^0 * ((c*(h-b)) + s*(-b*c + b*h + s*(b*h - c*h)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₄ =>
    change 1 * (det4 (star 1 h) (near b 1) (near 1 0) (near c (-s))) = s^0 * (((1-c)*(h-b)) + s*(b*c - b*h - c + h))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₁ =>
    change 1 * (det4 (near c 0) (near b 1) (near 1 0) (near 0 (s^2))) = s^2 * ((b*(1-c)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₂ =>
    change 1 * (-(det4 (star 1 h) (near c 0) (near 1 0) (near 0 (s^2)))) = s^2 * ((h*(1-c)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₃ =>
    change 1 * (det4 (star 1 h) (near b 1) (near c 0) (near 0 (s^2))) = s^0 * ((c*(h-b)) + s*(s*(b*h - c*h)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₄ =>
    change 1 * (det4 (star 1 h) (near b 1) (near 1 0) (near c 0)) = s^0 * (((1-c)*(h-b)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case cross =>
    change 1 * (det4 (near c (-s)) (near c 0) (near 1 0) (near 0 (s^2))) = s^3 * ((c*(1-c)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case height =>
    change 1 * (det4 (star 1 h) (near b 1) (near c (-s)) (near c 0)) = s^1 * (((c-b)*(c-h)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring

theorem outerPositive_signs {b c h : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (hbh : b < h) (hhc : h < c) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ChamberSigns 1 (outerPositive b c h s) := by
  apply small_scale (σ := 1) (P := outerPositive b c h) outerPositivePower (outerPositiveLeading b c h)
    (fun j s => outerPositiveRemainder b c h s j)
  · intro j
    have hgap0 : 0 < c := by linarith
    have hgap1 : 0 < c-b := by linarith
    have hgap2 : 0 < 1-b := by linarith
    have hgap3 : 0 < 1-c := by linarith
    have hgap4 : 0 < h := by linarith
    have hgap5 : 0 < h-b := by linarith
    have hgap6 : 0 < c-h := by linarith
    have hgap7 : 0 < 1-h := by linarith
    cases j <;> dsimp [outerPositiveLeading] <;> first | assumption | positivity
  · intro j
    cases j <;> dsimp [outerPositiveRemainder] <;> fun_prop
  · exact outerPositive_factor b c h

end
end Trefoil.DirectSampling
