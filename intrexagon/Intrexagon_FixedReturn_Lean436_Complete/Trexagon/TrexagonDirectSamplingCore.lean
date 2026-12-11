import TrexagonCompat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Trefoil.DirectSampling
open Filter Set
open scoped Topology
noncomputable section

abbrev Row := Fin 4 → ℝ
abbrev Samples := Fin 6 → Row

def near (x v : ℝ) : Row := ![1, x, v, x*v]
def star (y z : ℝ) : Row := ![0, 0, y, z]

def longitudinal (p q : Row) : ℝ := p 0*q 1 - p 1*q 0
def transverse (p q : Row) : ℝ := p 2*q 3 - p 3*q 2

def det4 (a b c d : Row) : ℝ :=
    longitudinal c d * transverse a b - longitudinal b d * transverse a c
  + longitudinal b c * transverse a d + longitudinal a d * transverse b c
  - longitudinal a c * transverse b d + longitudinal a b * transverse c d

theorem long_near (a u b v : ℝ) :
    longitudinal (near a u) (near b v) = b-a := by change 1*b-a*1 = _; ring
theorem long_star_left (y z : ℝ) (r : Row) :
    longitudinal (star y z) r = 0 := by change 0*r 1-0*r 0 = _; ring
theorem long_star_right (y z : ℝ) (r : Row) :
    longitudinal r (star y z) = 0 := by change r 0*0-r 1*0 = _; ring
theorem trans_near (a u b v : ℝ) :
    transverse (near a u) (near b v) = u*v*(b-a) := by
  change u*(b*v) - (a*u)*v = _; ring
theorem trans_star_left (y z a u : ℝ) :
    transverse (star y z) (near a u) = -u*(z-a*y) := by
  change y*(a*u)-z*u = _; ring
theorem trans_star_right (a u y z : ℝ) :
    transverse (near a u) (star y z) = u*(z-a*y) := by
  change u*z-(a*u)*y = _; ring

inductive Minor
  | frame | early₁ | early₂ | early₃ | early₄ | late₁ | late₂ | late₃ | late₄ | cross | height
  deriving DecidableEq

def signedMinor (P : Samples) : Minor → ℝ
  | .frame => det4 (P 1) (P 4) (P 5) (P 0)
  | .early₁ => -det4 (P 2) (P 4) (P 5) (P 0)
  | .early₂ => det4 (P 1) (P 2) (P 5) (P 0)
  | .early₃ => det4 (P 1) (P 4) (P 2) (P 0)
  | .early₄ => det4 (P 1) (P 4) (P 5) (P 2)
  | .late₁ => det4 (P 3) (P 4) (P 5) (P 0)
  | .late₂ => -det4 (P 1) (P 3) (P 5) (P 0)
  | .late₃ => det4 (P 1) (P 4) (P 3) (P 0)
  | .late₄ => det4 (P 1) (P 4) (P 5) (P 3)
  | .cross => det4 (P 2) (P 3) (P 5) (P 0)
  | .height => det4 (P 1) (P 4) (P 2) (P 3)

def ChamberSigns (σ : ℝ) (P : Samples) : Prop := ∀ j, 0 < σ * signedMinor P j

theorem small_scale {σ : ℝ} {P : ℝ → Samples}
    (n : Minor → ℕ) (lead : Minor → ℝ) (rem : Minor → ℝ → ℝ)
    (hpos : ∀ j, 0 < lead j) (hcont : ∀ j, Continuous (rem j))
    (hfactor : ∀ j s, σ * signedMinor (P s) j = s^(n j) * (lead j+s*rem j s)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ChamberSigns σ (P s) := by
  have each (j : Minor) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < σ * signedMinor (P s) j := by
    have hc : Continuous (fun s : ℝ => lead j + s * rem j s) :=
      continuous_const.add (continuous_id.mul (hcont j))
    have h0 : (0 : ℝ) < lead j + 0 * rem j 0 := by simpa using! hpos j
    have hclose : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < lead j+s*rem j s :=
      (hc.continuousAt.eventually_const_lt h0).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hclose] with s hs hp
    rw [hfactor]
    exact mul_pos (pow_pos (show 0 < s from hs) _) hp
  filter_upwards [each .frame, each .early₁, each .early₂, each .early₃, each .early₄,
    each .late₁, each .late₂, each .late₃, each .late₄, each .cross, each .height]
    with s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  intro j
  cases j <;> assumption

end
end Trefoil.DirectSampling
