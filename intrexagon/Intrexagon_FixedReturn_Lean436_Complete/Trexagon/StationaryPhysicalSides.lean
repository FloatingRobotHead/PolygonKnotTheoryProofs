import TrexagonCompat
import StationaryOrientedSides

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

private theorem side_transitive {a b c : ℝ} (ab : 0<a*b) (bc : 0<b*c) : 0<a*c := by
  rcases mul_pos_iff.mp ab with ⟨ha,hb⟩|⟨ha,hb⟩
  · rcases mul_pos_iff.mp bc with ⟨_,hc⟩|⟨hb',_⟩
    · exact mul_pos ha hc
    · linarith
  · rcases mul_pos_iff.mp bc with ⟨hb',_⟩|⟨_,hc⟩
    · linarith
    · exact mul_pos_of_neg_of_neg ha hc

theorem interior_physical_source_side
    {K : AnalyticKnot} {a t i p x Y : ℝ}
    (A : LateralHit K a 0 p) (D : LateralHit K t 1 p)
    (J : LateralHit K i x p) (hp : p∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) (ne : x≠p) (Y0 : Y≠0) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge (K.curve a) ((MarkSample.lateral D Y).sourcePoint w.1) u) 0=K.curve (i+w.2) 0 →
        (edge (K.curve a) ((MarkSample.lateral D Y).sourcePoint w.1) u) 1=K.curve (i+w.2) 1 →
        0 < (x-p)*((edge (K.curve a) ((MarkSample.lateral D Y).sourcePoint w.1) u) 2-
          K.curve (i+w.2) 2) := by
  let S : MarkSample K := .lateral A 0
  let T : MarkSample K := .lateral D Y
  let C := (1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.2 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.2 -
      (((1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.1 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.1)^2)/(p-x)
  have coeff : C = Y^2*(p*x*(1-x)/((p-1)*(p-x))) := by
    dsimp [C,S,T,MarkSample.point]
    field_simp [sub_ne_zero.mpr hp.2.ne,sub_ne_zero.mpr ne.symm] <;> ring
  have signC : 0<(x-p)*C := by
    rw [coeff,mul_left_comm]
    exact mul_pos (sq_pos_of_ne_zero Y0) (interior_physical_coefficient_sign hp hx ne)
  have C0 : C≠0 := by intro e; rw [e,mul_zero] at signC; exact lt_irrefl _ signC
  have side := sampled_connector_source_side J S T (by simp [S,T,MarkSample.point]) C0
  have stationary (e : ℝ) : S.sourcePoint e=K.curve a := by
    simp [S,MarkSample.sourcePoint,MarkSample.time,MarkSample.power,MarkSample.shift]
  filter_upwards [side] with w h
  intro u xeq yeq
  rw [←stationary w.1] at xeq yeq ⊢
  exact side_transitive signC (h u xeq yeq)

theorem endpoint_physical_source_side
    {K : AnalyticKnot} {a t i x Z : ℝ}
    (A : LateralHit K a 0 1) (D : ApexHit K t 1)
    (J : LateralHit K i x 1) (hx : x∈Ioo (0:ℝ) 1) (Z0 : Z≠0) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        (edge (K.curve a) ((MarkSample.apex D Z).sourcePoint w.1) u) 0=K.curve (i+w.2) 0 →
        (edge (K.curve a) ((MarkSample.apex D Z).sourcePoint w.1) u) 1=K.curve (i+w.2) 1 →
        0 < Z*((edge (K.curve a) ((MarkSample.apex D Z).sourcePoint w.1) u) 2-
          K.curve (i+w.2) 2) := by
  let S : MarkSample K := .lateral A 0
  let T : MarkSample K := .apex D Z
  have C0 : (1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.2 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.2 -
      (((1-(x-S.point.1)/(T.point.1-S.point.1))*S.point.2.1 +
      ((x-S.point.1)/(T.point.1-S.point.1))*T.point.2.1)^2)/(1-x) ≠ 0 := by
    simpa [S,T,MarkSample.point] using! mul_ne_zero hx.1.ne' Z0
  have side := sampled_connector_source_side J S T (by simp [S,T,MarkSample.point]) C0
  have stationary (e : ℝ) : S.sourcePoint e=K.curve a := by
    simp [S,MarkSample.sourcePoint,MarkSample.time,MarkSample.power,MarkSample.shift]
  filter_upwards [side] with w h
  intro u xeq yeq
  rw [←stationary w.1] at xeq yeq ⊢
  have positive := h u xeq yeq
  simp only [S,T,MarkSample.point,sub_zero,div_one,zero_pow (by norm_num : 2≠0),zero_div,
    mul_zero,zero_mul,zero_add,add_zero,sub_zero] at positive
  rw [mul_assoc] at positive
  exact (mul_pos_iff_of_pos_left hx.1).mp positive

end
end Trefoil.Cone
