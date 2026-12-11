import TrexagonCompat
import TrexagonDirectSamplingCore

namespace Trefoil.DirectSampling
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 8000000

def outerSector (b c y z s : ℝ) : Samples :=
  ![near 0 (s^2), star y z, near c (-s), near b s, near b (-1), near 1 0]

private def outerSectorPower : Minor → ℕ
  | .frame => 0
  | .early₁ => 1
  | .early₂ => 1
  | .early₃ => 0
  | .early₄ => 0
  | .late₁ => 2
  | .late₂ => 1
  | .late₃ => 0
  | .late₄ => 0
  | .cross => 2
  | .height => 0

private def outerSectorLeading (b c y z : ℝ) : Minor → ℝ
  | .frame => z-b*y
  | .early₁ => c-b
  | .early₂ => z-c*y
  | .early₃ => c*(z-b*y)
  | .early₄ => (1-c)*(z-b*y)
  | .late₁ => b*(1-b)
  | .late₂ => z-b*y
  | .late₃ => b*(z-b*y)
  | .late₄ => (1-b)*(z-b*y)
  | .cross => c-b
  | .height => (c-b)*(z-b*y)

private def outerSectorRemainder (b c y z s : ℝ) : Minor → ℝ
  | .frame => s*(-b*z + z)
  | .early₁ => b*c - b + s*(-b*c + c)
  | .early₂ => -c*z + z
  | .early₃ => b*c*y - b*z + s*(-b*z + c*z)
  | .early₄ => -b*c*y + b*z + c*y - z
  | .late₁ => -b^2 + b
  | .late₂ => b*z - z
  | .late₃ => -b^2*y + b*z
  | .late₄ => b^2*y - b*y - b*z + z
  | .cross => 2*b*c - b - c
  | .height => b^2*y - b*c*y - b*z + c*z

private theorem outerSector_factor (b c y z : ℝ) (j : Minor) (s : ℝ) :
    (-1) * signedMinor (outerSector b c y z s) j =
      s^(outerSectorPower j) * (outerSectorLeading b c y z j + s * outerSectorRemainder b c y z s j) := by
  cases j
  case frame =>
    change (-1) * (det4 (star y z) (near b (-1)) (near 1 0) (near 0 (s^2))) = s^0 * ((z-b*y) + s*(s*(-b*z + z)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₁ =>
    change (-1) * (-(det4 (near c (-s)) (near b (-1)) (near 1 0) (near 0 (s^2)))) = s^1 * ((c-b) + s*(b*c - b + s*(-b*c + c)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₂ =>
    change (-1) * (det4 (star y z) (near c (-s)) (near 1 0) (near 0 (s^2))) = s^1 * ((z-c*y) + s*(-c*z + z))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₃ =>
    change (-1) * (det4 (star y z) (near b (-1)) (near c (-s)) (near 0 (s^2))) = s^0 * ((c*(z-b*y)) + s*(b*c*y - b*z + s*(-b*z + c*z)))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case early₄ =>
    change (-1) * (det4 (star y z) (near b (-1)) (near 1 0) (near c (-s))) = s^0 * (((1-c)*(z-b*y)) + s*(-b*c*y + b*z + c*y - z))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₁ =>
    change (-1) * (det4 (near b s) (near b (-1)) (near 1 0) (near 0 (s^2))) = s^2 * ((b*(1-b)) + s*(-b^2 + b))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₂ =>
    change (-1) * (-(det4 (star y z) (near b s) (near 1 0) (near 0 (s^2)))) = s^1 * ((z-b*y) + s*(b*z - z))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₃ =>
    change (-1) * (det4 (star y z) (near b (-1)) (near b s) (near 0 (s^2))) = s^0 * ((b*(z-b*y)) + s*(-b^2*y + b*z))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case late₄ =>
    change (-1) * (det4 (star y z) (near b (-1)) (near 1 0) (near b s)) = s^0 * (((1-b)*(z-b*y)) + s*(b^2*y - b*y - b*z + z))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case cross =>
    change (-1) * (det4 (near c (-s)) (near b s) (near 1 0) (near 0 (s^2))) = s^2 * ((c-b) + s*(2*b*c - b - c))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring
  case height =>
    change (-1) * (det4 (star y z) (near b (-1)) (near c (-s)) (near b s)) = s^0 * (((c-b)*(z-b*y)) + s*(b^2*y - b*c*y - b*z + c*z))
    simp only [det4, long_near, long_star_left, long_star_right, trans_near, trans_star_left, trans_star_right]
    ring

theorem outerSector_signs {b c y z : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (hp : 0 < z-b*y) (hq : 0 < z-c*y) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ChamberSigns (-1) (outerSector b c y z s) := by
  apply small_scale (σ := (-1)) (P := outerSector b c y z) outerSectorPower (outerSectorLeading b c y z)
    (fun j s => outerSectorRemainder b c y z s j)
  · intro j
    have hgap0 : 0 < c := by linarith
    have hgap1 : 0 < c-b := by linarith
    have hgap2 : 0 < 1-b := by linarith
    have hgap3 : 0 < 1-c := by linarith
    cases j <;> dsimp [outerSectorLeading] <;> first | assumption | positivity
  · intro j
    cases j <;> dsimp [outerSectorRemainder] <;> fun_prop
  · exact outerSector_factor b c y z
end
end Trefoil.DirectSampling
