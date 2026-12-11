import TrexagonCompat
import StationarySampledConnectors

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

theorem left_natural_coefficient {p x Y Z : ℝ} (p0 : p≠0) (px : p≠x) :
    (1-x/p)*(Y^2/p)+(x/p)*Z-((1-x/p)*Y)^2/(p-x) = (x/p)*Z := by
  field_simp [p0,sub_ne_zero.mpr px] <;> ring
theorem right_natural_coefficient {p x Y Z : ℝ} (p1 : p≠1) (px : p≠x) :
    (1-(x-p)/(1-p))*Z+((x-p)/(1-p))*(Y^2/(p-1))-
      (((x-p)/(1-p))*Y)^2/(p-x) = ((1-x)/(1-p))*Z := by
  field_simp [sub_ne_zero.mpr p1,sub_ne_zero.mpr p1.symm,sub_ne_zero.mpr px] <;> ring
theorem natural_left_source_side {K : AnalyticKnot} {a c i x p Y Z : ℝ}
    (left : LateralHit K a 0 p) (apex : ApexHit K c p)
    (site : LateralHit K i x p) (hx : x∈Ioo (0:ℝ) p) (Z0 : Z≠0) :
    let A : MarkSample K := .lateral left Y
    let P : MarkSample K := .apex apex Z
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge (A.sourcePoint w.1) (P.sourcePoint w.1) u) 0=K.curve (i+w.2) 0 →
        (edge (A.sourcePoint w.1) (P.sourcePoint w.1) u) 1=K.curve (i+w.2) 1 →
        0 < Z*((edge (A.sourcePoint w.1) (P.sourcePoint w.1) u) 2-K.curve (i+w.2) 2) := by
  have ppos := hx.1.trans hx.2
  let A : MarkSample K := .lateral left Y
  let P : MarkSample K := .apex apex Z
  have coeff : (1-(x-A.point.1)/(P.point.1-A.point.1))*A.point.2.2 +
      ((x-A.point.1)/(P.point.1-A.point.1))*P.point.2.2 -
      (((1-(x-A.point.1)/(P.point.1-A.point.1))*A.point.2.1 +
      ((x-A.point.1)/(P.point.1-A.point.1))*P.point.2.1)^2)/(p-x) = (x/p)*Z := by
    simpa [A,P,MarkSample.point] using!
      (left_natural_coefficient (Y:=Y) (Z:=Z) ppos.ne' hx.2.ne')
  have factor : 0<x/p := div_pos hx.1 ppos
  have side := sampled_connector_source_side site A P
    (by simpa [A,P,MarkSample.point] using! ppos.ne')
    (by rw [coeff]; exact mul_ne_zero factor.ne' Z0)
  filter_upwards [side] with w h
  intro u xeq yeq
  have s := h u xeq yeq
  rw [coeff,mul_assoc] at s
  exact (mul_pos_iff_of_pos_left factor).mp s

theorem natural_right_source_side {K : AnalyticKnot} {t c i x p Y Z : ℝ}
    (right : LateralHit K t 1 p) (apex : ApexHit K c p)
    (site : LateralHit K i x p) (hx : x∈Ioo p (1:ℝ)) (Z0 : Z≠0) :
    let P : MarkSample K := .apex apex Z
    let B : MarkSample K := .lateral right Y
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge (P.sourcePoint w.1) (B.sourcePoint w.1) u) 0=K.curve (i+w.2) 0 →
        (edge (P.sourcePoint w.1) (B.sourcePoint w.1) u) 1=K.curve (i+w.2) 1 →
        0 < Z*((edge (P.sourcePoint w.1) (B.sourcePoint w.1) u) 2-K.curve (i+w.2) 2) := by
  have p1 := hx.1.trans hx.2
  let P : MarkSample K := .apex apex Z
  let B : MarkSample K := .lateral right Y
  have coeff : (1-(x-P.point.1)/(B.point.1-P.point.1))*P.point.2.2 +
      ((x-P.point.1)/(B.point.1-P.point.1))*B.point.2.2 -
      (((1-(x-P.point.1)/(B.point.1-P.point.1))*P.point.2.1 +
      ((x-P.point.1)/(B.point.1-P.point.1))*B.point.2.1)^2)/(p-x) =
      ((1-x)/(1-p))*Z := by
    simpa [P,B,MarkSample.point] using!
      (right_natural_coefficient (Y:=Y) (Z:=Z) p1.ne hx.1.ne)
  have factor : 0<(1-x)/(1-p) := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr p1)
  have side := sampled_connector_source_side site P B
    (by simpa [P,B,MarkSample.point] using! p1.ne')
    (by rw [coeff]; exact mul_ne_zero factor.ne' Z0)
  filter_upwards [side] with w h
  intro u xeq yeq
  have s := h u xeq yeq
  rw [coeff,mul_assoc] at s
  exact (mul_pos_iff_of_pos_left factor).mp s

theorem interior_physical_coefficient_sign {p x : ℝ}
    (hp : p∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) (ne : x≠p) :
    0 < (x-p)*(p*x*(1-x)/((p-1)*(p-x))) := by
  have eq : (x-p)*(p*x*(1-x)/((p-1)*(p-x))) = p*x*(1-x)/(1-p) := by
    field_simp [sub_ne_zero.mpr hp.2.ne,sub_ne_zero.mpr hp.2.ne',sub_ne_zero.mpr ne.symm] <;> ring
  rw [eq]
  exact div_pos (mul_pos (mul_pos hp.1 hx.1) (sub_pos.mpr hx.2)) (sub_pos.mpr hp.2)

end
end Trefoil.Cone
