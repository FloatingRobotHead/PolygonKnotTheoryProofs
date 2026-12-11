import TrexagonCompat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Trefoil.Developable
open Set Filter
open scoped Topology

structure LateralGerm (level curvature : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  x_limit : Tendsto x (𝓝[≠] 0) (𝓝 level)
  height_limit : Tendsto (fun s => z s / (y s)^2) (𝓝[≠] 0) (𝓝 curvature)

private theorem comparison_coefficient {a b c p : ℝ}
    (a0 : a ≠ 0) (a1 : a+b ≠ 0) (ap : a+b*p ≠ 0)
    (curved : c ≠ 0) (hp : p ∈ Ioo (0:ℝ) 1) :
    c/(2*(a+b)) - p*(c/(2*(a+b*p))) =
        c*a*(1-p)/(2*(a+b)*(a+b*p)) ∧
    c/(2*(a+b)) - p*(c/(2*(a+b*p))) ≠ 0 := by
  have eq : c/(2*(a+b)) - p*(c/(2*(a+b*p))) =
      c*a*(1-p)/(2*(a+b)*(a+b*p)) := by field_simp <;> ring
  exact ⟨eq, eq.symm ▸ div_ne_zero (mul_ne_zero (mul_ne_zero curved a0)
    (sub_ne_zero.mpr hp.2.ne')) (mul_ne_zero (mul_ne_zero (by norm_num) a1) ap)⟩

theorem regular_site_same_side {a b c p : ℝ}
    (h0 : a ≠ 0) (h1 : a+b ≠ 0) (hpH : a+b*p ≠ 0)
    (curved : c ≠ 0) (hp : p ∈ Ioo (0:ℝ) 1)
    (D : LateralGerm 1 (c/(2*(a+b))))
    (I : LateralGerm p (c/(2*(a+b*p)))) :
    let k := c*a*(1-p)/(2*(a+b)*(a+b*p))
    ∀ᶠ w : ℝ × ℝ in (𝓝[≠] 0) ×ˢ (𝓝[≠] 0),
      ∀ u : ℝ, I.x w.2 = u*D.x w.1 → I.y w.2 = u*D.y w.1 →
        D.y w.1 ≠ 0 → 0 < k*(u*D.z w.1-I.z w.2) := by
  let k := c*a*(1-p)/(2*(a+b)*(a+b*p))
  obtain ⟨formula, nonzero⟩ := comparison_coefficient h0 h1 hpH curved hp
  have k0 : k ≠ 0 := fun h => nonzero (formula.trans h)
  let F := (𝓝[≠] (0:ℝ)) ×ˢ (𝓝[≠] (0:ℝ))
  have dx : Tendsto (fun w : ℝ × ℝ => D.x w.1) F (𝓝 1) :=
    D.x_limit.comp tendsto_fst
  have ix : Tendsto (fun w : ℝ × ℝ => I.x w.2) F (𝓝 p) :=
    I.x_limit.comp tendsto_snd
  have dz := (D.x_limit.mul D.height_limit).comp
    (tendsto_fst : Tendsto Prod.fst F (𝓝[≠] (0:ℝ)))
  have iz := (I.x_limit.mul I.height_limit).comp
    (tendsto_snd : Tendsto Prod.snd F (𝓝[≠] (0:ℝ)))
  have diff : Tendsto (fun w : ℝ × ℝ =>
      D.x w.1*(D.z w.1/(D.y w.1)^2) - I.x w.2*(I.z w.2/(I.y w.2)^2))
      F (𝓝 k) := by
    simpa only [Function.comp_def, Pi.mul_apply, one_mul, ← formula, k] using! dz.sub iz
  have sign := ((tendsto_const_nhds (x := k)).mul diff).eventually
    (Ioi_mem_nhds (mul_self_pos.mpr k0))
  filter_upwards [sign, dx.eventually (Ioi_mem_nhds zero_lt_one),
    ix.eventually (Ioi_mem_nhds hp.1)] with w hs hd hi
  intro u hx hy nz
  change 0 < D.x w.1 at hd
  change 0 < I.x w.2 at hi
  change 0 < k * (D.x w.1*(D.z w.1/(D.y w.1)^2) -
      I.x w.2*(I.z w.2/(I.y w.2)^2)) at hs
  have up : 0 < u := (mul_pos_iff_of_pos_right hd).mp (hx ▸ hi)
  have eq : k*(u*D.z w.1 - I.z w.2) =
      (k*(D.x w.1*(D.z w.1/(D.y w.1)^2) -
      I.x w.2*(I.z w.2/(I.y w.2)^2))) *
        ((u*(D.y w.1)^2)/D.x w.1) := by
    rw [hx, hy]
    field_simp [nz, up.ne', hd.ne']
    <;> ring
  exact eq.symm ▸ mul_pos hs (div_pos (mul_pos up (sq_pos_of_ne_zero nz)) hd)

theorem stationary_endpoint_connector_side {a j κ : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hj : j ∈ Ioo (0:ℝ) 1)
    (ne : j ≠ a) (curved : κ ≠ 0) :
    0 < κ * (if a < j then κ*a*(1-j)*(j-a)/(2*j*(1-a)^2)
              else κ*a*(1-j/a)/(2*(1-a))) := by
  have ha' := sub_pos.mpr ha.2
  have hj' := sub_pos.mpr hj.2
  have sq := sq_pos_of_ne_zero curved
  split_ifs with after
  · rw [mul_div_assoc', show κ*(κ*a*(1-j)*(j-a)) = κ^2*a*(1-j)*(j-a) by ring]
    exact div_pos (mul_pos (mul_pos (mul_pos sq ha.1) hj') (sub_pos.mpr after))
      (mul_pos (mul_pos (by norm_num) hj.1) (sq_pos_of_pos ha'))
  · have before := lt_of_le_of_ne (le_of_not_gt after) ne
    have lt1 := (div_lt_one ha.1).mpr before
    rw [mul_div_assoc', show κ*(κ*a*(1-j/a)) = κ^2*a*(1-j/a) by ring]
    exact div_pos (mul_pos (mul_pos sq ha.1) (sub_pos.mpr lt1)) (mul_pos (by norm_num) ha')

end Trefoil.Developable
