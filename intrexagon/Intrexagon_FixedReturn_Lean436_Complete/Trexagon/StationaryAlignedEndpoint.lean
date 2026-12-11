import TrexagonCompat
import StationaryConeInversions
import PhysicalWallInversion
import PhysicalWallProtection

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
open PhysicalWall
open private inverted_of_unaligned from PhysicalWallTransition

noncomputable section

theorem LateralHit.at_rail {K : AnalyticKnot} {τ x p : ℝ}
    (G : LateralHit K τ x p) : K.curve τ = toSpace (x,0,0) := by
  have h := G.germ.self_of_nhds
  simp only [add_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)] at h
  ext j
  fin_cases j
  · exact G.level
  · exact h.1
  · exact h.2

theorem ApexHit.at_rail {K : AnalyticKnot} {τ p : ℝ}
    (G : ApexHit K τ p) : K.curve τ = toSpace (p,0,0) := by
  have h := G.germ.self_of_nhds
  simp only [add_zero, zero_mul] at h
  ext j
  fin_cases j
  · exact G.level
  · exact h.1
  · exact h.2

structure StationaryEndpointGeometry (K : AnalyticKnot) (a t : ℝ) where
  apexLevel : ℝ
  positive : 0 < apexLevel
  anchor : LateralHit K a 0 apexLevel
  apex : ApexHit K t apexLevel
  ordinary : ∀ (s x : ℝ), s ∈ Ioo a t → x ∈ Ioo 0 apexLevel →
    K.curve s = toSpace (x,0,0) → Nonempty (LateralHit K s x apexLevel)

namespace StationaryEndpointGeometry

theorem no_inversion {K : AnalyticKnot} {a t : ℝ}
    (D : StationaryEndpointGeometry K a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (noHexagon : ¬HasTrefoilHexagon K) :
    ¬Inverted (source K a t) (axis K a t) := by
  intro inv
  obtain ⟨s,r,x,y,as,sr,rt,x0,xy,y1,atR,atS⟩ :=
    alternating_quadrisecant ha ht inv
  have coordinate (q : ℝ) :
      edge (K.curve a) (K.curve t) q = toSpace (q*D.apexLevel,0,0) := by
    rw [D.anchor.at_rail,D.apex.at_rail]
    ext j
    fin_cases j <;> simp [edge,toSpace,PiLp.add_apply,PiLp.smul_apply]
  have xp : x*D.apexLevel ∈ Ioo 0 D.apexLevel :=
    ⟨mul_pos x0 D.positive, by nlinarith [mul_pos (sub_pos.mpr (xy.trans y1)) D.positive]⟩
  have yp : y*D.apexLevel ∈ Ioo 0 D.apexLevel :=
    ⟨mul_pos (x0.trans xy) D.positive, by nlinarith [mul_pos (sub_pos.mpr y1) D.positive]⟩
  obtain ⟨B⟩ := D.ordinary r (x*D.apexLevel) ⟨as.trans sr,rt⟩ xp
    (atR.trans (coordinate x))
  obtain ⟨C⟩ := D.ordinary s (y*D.apexLevel) ⟨as,sr.trans rt⟩ yp
    (atS.trans (coordinate y))
  exact noHexagon (stationary_endpoint_inversion xp.1
    (mul_lt_mul_of_pos_right xy D.positive) yp.2
    as sr rt ht.2 D.anchor C B D.apex)

theorem aligned {K : AnalyticKnot} {a t : ℝ}
    (D : StationaryEndpointGeometry K a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (noHexagon : ¬HasTrefoilHexagon K) :
    Aligned (source K a t) (axis K a t) := by
  by_contra h
  exact D.no_inversion ha ht noHexagon
    (inverted_of_unaligned
      (sub_ne_zero.mpr (Cap.distinct_anchor K ha ht).symm) h)

theorem protected_spectators {K : AnalyticKnot} {a t u p : ℝ}
    (D : StationaryEndpointGeometry K a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    ∃ eps>0, ∀ c : Space, ‖c‖ ≤ eps →
      Disjoint (sweep c (cthickening eps
        (leftLoop (source K a t) (axis K a t) u p)))
        (cthickening eps (sites K a t (Ioc p 1))) ∧
      Disjoint (sweep c (cthickening eps (sites K a t (Ico 0 p))))
        (cthickening eps (rightLoop (source K a t) (axis K a t) u p)) :=
  PhysicalWall.protected_spectators K ha ht exposed (D.aligned ha ht noHexagon) hu hp hit

theorem nearby_private_protection {K : AnalyticKnot} {a t u p : ℝ}
    (D : StationaryEndpointGeometry K a t)
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHexagon : ¬HasTrefoilHexagon K)
    (hu : u ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hit : source K a t u = p • axis K a t) :
    let s := (1-u)*t+u*a
    ∃ eps>0, ∀ᶠ z : (ℝ×ℝ)×(ℝ×ℝ) in 𝓝 ((s,t),(a,s)),
      let c := K.curve z.1.2-K.curve t
      let B := cthickening eps (sites K a t (Ico 0 p))
      let C := cthickening eps (sites K a t (Ioc p 1))
      Disjoint (sweep c B) (privateArc K t z.2 ∪ C) ∧
      Disjoint (sweep c (privateArc K t z.1)) C :=
  PhysicalWall.nearby_private_protection K ha ht exposed (D.aligned ha ht noHexagon) hu hp hit

end StationaryEndpointGeometry
end
end Trefoil.Cone
