import TrexagonCompat
import TrexagonDirectSamplingCore

namespace Trefoil.DirectSampling
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 8000000

def middleLow (b c h s : ℝ) : Samples :=
  ![near 0 0, near c (-1), near c 0, star 1 h, near b (-s), near 1 (-(s^2))]

private def middleLowPower : Minor → ℕ
  | .frame => 1
  | .early₁ => 3
  | .early₂ => 2
  | .early₃ => 1
  | .early₄ => 1
  | .late₁ => 1
  | .late₂ => 0
  | .late₃ => 0
  | .late₄ => 0
  | .cross => 2
  | .height => 0

private def middleLowLeading (b c h : ℝ) : Minor → ℝ
  | .frame => c-b
  | .early₁ => c*(1-b)
  | .early₂ => c*(1-c)
  | .early₃ => c*(c-b)
  | .early₄ => (1-c)*(c-b)
  | .late₁ => b-h
  | .late₂ => c-h
  | .late₃ => b*(c-h)
  | .late₄ => (1-b)*(c-h)
  | .cross => c*(1-h)
  | .height => (c-b)*(c-h)

private def middleLowRemainder (b c h s : ℝ) : Minor → ℝ
  | .frame => -b*c + b + s*(b*c - c)
  | .early₁ => 0
  | .early₂ => 0
  | .early₃ => 0
  | .early₄ => -b*c + b + c^2 - c
  | .late₁ => b*h - b
  | .late₂ => s*(c*h - c)
  | .late₃ => -b*c + c*h
  | .late₄ => b*c - b - c*h + h + s*(-b*h + b + c*h - c)
  | .cross => 0
  | .height => 0

private theorem middleLow_factor (b c h : ℝ) (j : Minor) (s : ℝ) :
    1 * signedMinor (middleLow b c h s) j =
      s^(middleLowPower j) * (middleLowLeading b c h j + s * middleLowRemainder b c h s j) := by
  cases j
  case frame =>
    change 1 * (det4 (near c (-1)) (near b (-s)) (near 1 (-(s^2))) (near 0 0)) = s^1 * ((c-b) + s*(-b*c + b + s*(b*c - c)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₁ =>
    change 1 * (-(det4 (near c 0) (near b (-s)) (near 1 (-(s^2))) (near 0 0))) = s^3 * ((c*(1-b)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₂ =>
    change 1 * (det4 (near c (-1)) (near c 0) (near 1 (-(s^2))) (near 0 0)) = s^2 * ((c*(1-c)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₃ =>
    change 1 * (det4 (near c (-1)) (near b (-s)) (near c 0) (near 0 0)) = s^1 * ((c*(c-b)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₄ =>
    change 1 * (det4 (near c (-1)) (near b (-s)) (near 1 (-(s^2))) (near c 0)) = s^1 * (((1-c)*(c-b)) + s*(-b*c + b + c^2 - c))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₁ =>
    change 1 * (det4 (star 1 h) (near b (-s)) (near 1 (-(s^2))) (near 0 0)) = s^1 * ((b-h) + s*(b*h - b))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₂ =>
    change 1 * (-(det4 (near c (-1)) (star 1 h) (near 1 (-(s^2))) (near 0 0))) = s^0 * ((c-h) + s*(s*(c*h - c)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₃ =>
    change 1 * (det4 (near c (-1)) (near b (-s)) (star 1 h) (near 0 0)) = s^0 * ((b*(c-h)) + s*(-b*c + c*h))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₄ =>
    change 1 * (det4 (near c (-1)) (near b (-s)) (near 1 (-(s^2))) (star 1 h)) = s^0 * (((1-b)*(c-h)) + s*(b*c - b - c*h + h + s*(-b*h + b + c*h - c)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case cross =>
    change 1 * (det4 (near c 0) (star 1 h) (near 1 (-(s^2))) (near 0 0)) = s^2 * ((c*(1-h)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case height =>
    change 1 * (det4 (near c (-1)) (near b (-s)) (near c 0) (star 1 h)) = s^0 * (((c-b)*(c-h)) + s*(0))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring

theorem middleLow_signs {b c h : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (hhb : h < b) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ChamberSigns 1 (middleLow b c h s) := by
  apply small_scale (σ := 1) (P := middleLow b c h) middleLowPower (middleLowLeading b c h)
    (fun j s => middleLowRemainder b c h s j)
  · intro j
    have hgap0 : 0 < c := by linarith
    have hgap1 : 0 < c-b := by linarith
    have hgap2 : 0 < 1-b := by linarith
    have hgap3 : 0 < 1-c := by linarith
    have hgap4 : 0 < b-h := by linarith
    have hgap5 : 0 < c-h := by linarith
    have hgap6 : 0 < 1-h := by linarith
    cases j <;> dsimp [middleLowLeading] <;> first | assumption | positivity
  · intro j
    cases j <;> dsimp [middleLowRemainder] <;> fun_prop
  · exact middleLow_factor b c h

end
end Trefoil.DirectSampling
