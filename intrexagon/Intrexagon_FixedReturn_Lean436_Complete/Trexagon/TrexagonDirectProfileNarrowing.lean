import TrexagonCompat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Trefoil.DirectNarrowing
open Set Filter Metric
open scoped Topology
noncomputable section

variable {ι E : Type*} [DecidableEq ι]

theorem old_mul_narrow (old narrow : ℝ → ℝ)
    (plateau : ∀ x, narrow x ≠ 0 → old x = 1) :
    (fun x => old x * narrow x) = narrow := by
  funext x
  by_cases h : narrow x = 0
  · rw [h, mul_zero]
  · rw [plateau _ h, one_mul]

def maskedArc (bent : (ι → ℝ) → ℝ → E) (coeff : ι → ℝ) (j : ι)
    (mask : ℝ → ℝ) (p : ℝ × ℝ) (u : ℝ) : E :=
  bent (Function.update coeff j (p.1 + p.2 * mask u)) u

def weights (d θ : ℝ) : ℝ × ℝ := (d * (1-θ), d*θ)

theorem masked_no_interior {a t : ℝ} (bent : (ι → ℝ) → ℝ → E)
    (ret : ℝ → E) (site : ι → ℝ) (j : ι) (coeff : ι → ℝ)
    (mask : ℝ → ℝ) (one : mask (site j) = 1)
    (spectators : ∀ k, k ≠ j → coeff k ≠ 0)
    (central : ∀ b u, u ∈ Ioo a t → ∀ v, v ∈ Ioo (0:ℝ) 1 →
      bent b u = ret v → ∃ k, b k = 0 ∧ u = site k)
    {d : ℝ} (nonzero : d ≠ 0) (θ : ℝ) :
    ∀ u ∈ Ioo a t, ∀ v ∈ Ioo (0:ℝ) 1,
      maskedArc bent coeff j mask (weights d θ) u ≠ ret v := by
  intro u hu v hv meet
  obtain ⟨k, vanishes, atSite⟩ := central _ u hu v hv meet
  by_cases same : k = j
  · subst k
    rw [atSite] at vanishes
    simp only [weights, Function.update_self, one, mul_one] at vanishes
    exact nonzero (by linarith only [vanishes])
  · exact spectators k same (by simpa only [Function.update_of_ne same] using! vanishes)

theorem weights_in_neighborhood {Good : ℝ × ℝ → Prop}
    (near : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), Good p) :
    ∃ r > 0, ∀ d : ℝ, |d| < r → ∀ θ ∈ Icc (0:ℝ) 1, Good (weights d θ) := by
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r,hr,?_⟩
  intro d hd θ hθ
  apply ball
  rw [Metric.mem_ball,Prod.dist_eq]
  change max (dist (d*(1-θ)) 0) (dist (d*θ) 0) < r
  simp only [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ.2),
    abs_of_nonneg hθ.1, max_lt_iff]
  constructor
  · exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg d) (by linarith [hθ.1])) hd
  · exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg d) hθ.2) hd

theorem uniform_narrow_height {l r : ℝ} (lr : l ≤ r)
    {H Q h q : ℝ → ℝ} (gain : ℝ)
    (hH : ∀ u ∈ Icc l r, HasDerivAt H (h u) u)
    (hQ : ∀ u ∈ Icc l r, HasDerivAt Q (q u) u)
    (hc : ContinuousOn h (Icc l r)) (qc : ContinuousOn q (Icc l r))
    (positive : ∀ u ∈ Icc l r, 0 < h u) :
    ∃ δ > 0, ∀ d : ℝ, |d| < δ →
      (∀ u ∈ Icc l r, 0 < deriv (fun x => H x + d * Q x * gain) u) ∧
      StrictMonoOn (fun x => H x + d * Q x * gain) (Icc l r) := by
  have ne : (Icc l r).Nonempty := ⟨l,left_mem_Icc.mpr lr⟩
  obtain ⟨v,hv,minimum⟩ := isCompact_Icc.exists_isMinOn ne hc
  have cb : ContinuousOn (fun u => |q u * gain|) (Icc l r) := (qc.mul continuousOn_const).abs
  obtain ⟨w,hw,maximum⟩ := isCompact_Icc.exists_isMaxOn ne cb
  let M := |q w * gain| + 1
  have posM : 0 < M := by dsimp [M]; linarith [abs_nonneg (q w * gain)]
  refine ⟨h v / M,div_pos (positive v hv) posM,?_⟩
  intro d hd
  have dsmall := (lt_div_iff₀ posM).mp hd
  have derivative (u) (hu : u ∈ Icc l r) :
      HasDerivAt (fun x => H x + d * Q x * gain) (h u + d * q u * gain) u :=
    (hH u hu).add (((hQ u hu).const_mul d).mul_const gain)
  have pos (u) (hu : u ∈ Icc l r) : 0 < deriv (fun x => H x+d*Q x*gain) u := by
    rw [(derivative u hu).deriv]
    have bound : |q u * gain| ≤ M := by
      have h' : |q u * gain| ≤ |q w * gain| := maximum hu
      dsimp [M]; linarith
    have lower : h v ≤ h u := minimum hu
    have small : |d * q u * gain| < h v := by
      rw [mul_assoc,abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (abs_nonneg d)) dsmall
    linarith [(abs_lt.mp small).1]
  exact ⟨pos,strictMonoOn_of_deriv_pos (convex_Icc l r)
    (fun u hu => (derivative u hu).continuousAt.continuousWithinAt)
    (fun u hu => pos u (interior_subset hu))⟩

theorem common_profile_narrowing {a t l r ρ : ℝ}
    (bent : (ι → ℝ) → ℝ → E) (ret : ℝ → E) (site : ι → ℝ)
    (j : ι) (coeff : ι → ℝ) (old mask : ℝ → ℝ)
    (plateau : ∀ x, mask x ≠ 0 → old x = 1)
    (one : mask (site j) = 1) (spectators : ∀ k, k ≠ j → coeff k ≠ 0)
    (central : ∀ b u, u ∈ Ioo a t → ∀ v, v ∈ Ioo (0:ℝ) 1 →
      bent b u = ret v → ∃ k, b k = 0 ∧ u = site k)
    (at' : a < t) (returnInj : InjOn ret (Icc 0 1))
    (fixed : ∀ p, maskedArc bent coeff j mask p a = ret 0 ∧
      maskedArc bent coeff j mask p t = ret 1)
    (good : ℝ × ℝ → Prop)
    (nearGood : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), good p)
    (embedded : ∀ p, good p → InjOn (maskedArc bent coeff j mask p) (Icc a t))
    (ρpos : 0 < ρ) (lr : l ≤ r) {H h q : ℝ → ℝ} (gain : ℝ)
    (hH : ∀ u ∈ Icc l r, HasDerivAt H (h u) u)
    (hQ : ∀ u ∈ Icc l r, HasDerivAt mask (q u) u)
    (hc : ContinuousOn h (Icc l r)) (qc : ContinuousOn q (Icc l r))
    (positive : ∀ u ∈ Icc l r, 0 < h u) :
    ∃ e ∈ Ioo (0:ℝ) ρ, ∀ d : ℝ, |d| = e →
      (∀ θ ∈ Icc (0:ℝ) 1, good (weights d θ) ∧
        (∀ x, ((weights d θ).1 + (weights d θ).2 * mask x) * old x =
          d*(1-θ)*old x + d*θ*mask x) ∧
        ∀ u ∈ Icc a t, ∀ v ∈ Icc (0:ℝ) 1,
        maskedArc bent coeff j mask (weights d θ) u = ret v ↔
          (u = a ∧ v = 0) ∨ (u = t ∧ v = 1)) ∧
      (∀ u ∈ Icc l r, 0 < deriv (fun x => H x + d * mask x * gain) u) ∧
      StrictMonoOn (fun x => H x + d * mask x * gain) (Icc l r) := by
  obtain ⟨R,hR,regular⟩ := weights_in_neighborhood nearGood
  obtain ⟨δ,hδ,mono⟩ := uniform_narrow_height lr gain hH hQ hc qc positive
  let e := min ρ (min R δ) / 2
  have ep : 0 < e := half_pos (lt_min ρpos (lt_min hR hδ))
  have eb : e < min ρ (min R δ) := half_lt_self (lt_min ρpos (lt_min hR hδ))
  refine ⟨e,⟨ep,eb.trans_le (min_le_left ..)⟩,?_⟩
  intro d hd
  have withR : |d| < R := hd ▸ (eb.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have withδ : |d| < δ := hd ▸ (eb.trans_le ((min_le_right ..).trans (min_le_right ..)))
  have dn : d ≠ 0 := fun hz => by simp [hz] at hd; linarith
  refine ⟨?_,mono d withδ⟩
  intro θ hθ
  have regularSlice := regular d withR θ hθ
  refine ⟨regularSlice,?_,?_⟩
  · intro x
    have prod : old x * mask x = mask x := congrFun (old_mul_narrow old mask plateau) x
    dsimp only [weights]
    calc
      (d*(1-θ) + d*θ*mask x)*old x = d*(1-θ)*old x + d*θ*(old x*mask x) := by ring
      _ = _ := by rw [prod]
  intro u hu v hv
  let p := weights d θ
  have emb := embedded _ regularSlice
  have fix := fixed p
  have left := left_mem_Icc.mpr at'.le
  have right := right_mem_Icc.mpr at'.le
  have zero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have unit : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  constructor
  · intro meet
    by_cases ua : u = a
    · exact Or.inl ⟨ua,returnInj hv zero (meet.symm.trans (ua ▸ fix.1))⟩
    by_cases ut : u = t
    · exact Or.inr ⟨ut,returnInj hv unit (meet.symm.trans (ut ▸ fix.2))⟩
    by_cases v0 : v = 0
    · exact False.elim (ua (emb hu left (meet.trans (v0 ▸ fix.1.symm))))
    by_cases v1 : v = 1
    · exact False.elim (ut (emb hu right (meet.trans (v1 ▸ fix.2.symm))))
    exact (masked_no_interior bent ret site j coeff mask one spectators central dn θ u
      ⟨lt_of_le_of_ne hu.1 (Ne.symm ua),lt_of_le_of_ne hu.2 ut⟩ v
      ⟨lt_of_le_of_ne hv.1 (Ne.symm v0),lt_of_le_of_ne hv.2 v1⟩ meet).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact fix.1
    · exact fix.2

end
end Trefoil.DirectNarrowing
