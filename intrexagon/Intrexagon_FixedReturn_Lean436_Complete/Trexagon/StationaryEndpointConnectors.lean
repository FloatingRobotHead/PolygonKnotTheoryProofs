import TrexagonCompat
import StationaryPhysicalSides

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

theorem endpoint_left_coefficient {q x Y : ℝ}
    (q0 : q≠0) (q1 : q≠1) (x1 : x≠1) :
    (x/q)*(Y^2/(1-q))-((x/q)*Y)^2/(1-x) =
      Y^2*x*(q-x)/(q^2*(1-q)*(1-x)) := by
  field_simp [q0,sub_ne_zero.mpr q1.symm,sub_ne_zero.mpr x1.symm] <;> ring
theorem endpoint_right_coefficient {q x Y Z : ℝ}
    (q1 : q≠1) (x1 : x≠1) :
    (1-(x-q)/(1-q))*(Y^2/(1-q))+((x-q)/(1-q))*Z-
      ((1-(x-q)/(1-q))*Y)^2/(1-x) = ((x-q)/(1-q))*Z := by
  field_simp [sub_ne_zero.mpr q1.symm,sub_ne_zero.mpr x1.symm] <;> ring
theorem endpoint_natural_left_source_side
    {K : AnalyticKnot} {a c i q x Y : ℝ}
    (A : LateralHit K a 0 1) (C : LateralHit K c q 1)
    (J : LateralHit K i x 1) (hq : q∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) q) (Y0 : Y≠0) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge (K.curve a) ((MarkSample.lateral C Y).sourcePoint w.1) u) 0=
          K.curve (i+w.2) 0 →
        (edge (K.curve a) ((MarkSample.lateral C Y).sourcePoint w.1) u) 1=
          K.curve (i+w.2) 1 →
        K.curve (i+w.2) 2 <
          (edge (K.curve a) ((MarkSample.lateral C Y).sourcePoint w.1) u) 2 := by
  let S : MarkSample K := .lateral A 0
  let T : MarkSample K := .lateral C Y
  let D := (1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.2 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.2 -
      (((1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.1 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.1)^2)/(1-x)
  have x1 : x<1 := hx.2.trans hq.2
  have coeff : D=Y^2*x*(q-x)/(q^2*(1-q)*(1-x)) := by
    simpa [D,S,T,MarkSample.point] using!
      (endpoint_left_coefficient (Y:=Y) hq.1.ne' hq.2.ne x1.ne)
  have Dpos : 0<D := by
    rw [coeff]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero Y0) hx.1) (sub_pos.mpr hx.2))
      (mul_pos (mul_pos (sq_pos_of_ne_zero hq.1.ne') (sub_pos.mpr hq.2)) (sub_pos.mpr x1))
  have side := sampled_connector_source_side J S T
    (by simpa [S,T,MarkSample.point] using! hq.1.ne') Dpos.ne'
  have stationary (e : ℝ) : S.sourcePoint e=K.curve a := by
    simp [S,MarkSample.sourcePoint,MarkSample.time,MarkSample.power,MarkSample.shift]
  filter_upwards [side] with w h
  intro u xeq yeq
  rw [←stationary w.1] at xeq yeq ⊢
  exact sub_pos.mp ((mul_pos_iff_of_pos_left Dpos).mp (h u xeq yeq))

theorem endpoint_natural_right_source_side
    {K : AnalyticKnot} {c t i q x Y Z : ℝ}
    (C : LateralHit K c q 1) (P : ApexHit K t 1)
    (J : LateralHit K i x 1) (hq : q<1)
    (hx : x∈Ioo q (1:ℝ)) (Z0 : Z≠0) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge ((MarkSample.lateral C Y).sourcePoint w.1)
          ((MarkSample.apex P Z).sourcePoint w.1) u) 0=K.curve (i+w.2) 0 →
        (edge ((MarkSample.lateral C Y).sourcePoint w.1)
          ((MarkSample.apex P Z).sourcePoint w.1) u) 1=K.curve (i+w.2) 1 →
        0 < Z*((edge ((MarkSample.lateral C Y).sourcePoint w.1)
          ((MarkSample.apex P Z).sourcePoint w.1) u) 2-K.curve (i+w.2) 2) := by
  let S : MarkSample K := .lateral C Y
  let T : MarkSample K := .apex P Z
  have coeff : (1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.2 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.2 -
      (((1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.1 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.1)^2)/(1-x) =
      ((x-q)/(1-q))*Z := by
    simpa [S,T,MarkSample.point] using!
      (endpoint_right_coefficient (Y:=Y) (Z:=Z) hq.ne hx.2.ne)
  have factor : 0<(x-q)/(1-q) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hq)
  have side := sampled_connector_source_side J S T
    (by simpa [S,T,MarkSample.point] using! hq.ne')
    (by rw [coeff]; exact mul_ne_zero factor.ne' Z0)
  filter_upwards [side] with w h
  intro u xeq yeq
  have s := h u xeq yeq
  rw [coeff,mul_assoc] at s
  exact (mul_pos_iff_of_pos_left factor).mp s

end
end Trefoil.Cone
