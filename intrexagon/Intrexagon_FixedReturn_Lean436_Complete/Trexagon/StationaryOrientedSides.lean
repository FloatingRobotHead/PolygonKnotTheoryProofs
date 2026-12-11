import TrexagonCompat
import StationaryNaturalSides
import StationaryAlignedEndpoint

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

theorem ApexHit.negative_sample {K : AnalyticKnot} {c p : ℝ}
    (G : ApexHit K c p) (e : ℝ) :
    (MarkSample.apex G (-G.vertical 0)).sourcePoint e=K.curve (c-e^2) := by
  simp [MarkSample.sourcePoint,MarkSample.time,MarkSample.power,MarkSample.shift,
    neg_div,div_self G.exits,sub_eq_add_neg]

theorem ApexHit.positive_sample {K : AnalyticKnot} {c p : ℝ}
    (G : ApexHit K c p) (e : ℝ) :
    (MarkSample.apex G (G.vertical 0)).sourcePoint e=K.curve (c+e^2) := by
  simp [MarkSample.sourcePoint,MarkSample.time,MarkSample.power,MarkSample.shift,
    div_self G.exits]

noncomputable def naturalConnector {K : AnalyticKnot} {a t p : ℝ}
    (A : LateralHit K a 0 p) (D : LateralHit K t 1 p)
    (c YA YD x e u : ℝ) : Space :=
  if x<p then edge ((MarkSample.lateral A YA).sourcePoint e) (K.curve (c-e^2)) u
  else edge (K.curve (c+e^2)) ((MarkSample.lateral D YD).sourcePoint e) u

theorem natural_connector_oriented_side
    {K : AnalyticKnot} {a t c i p x YA YD : ℝ}
    (A : LateralHit K a 0 p) (D : LateralHit K t 1 p)
    (P : ApexHit K c p) (J : LateralHit K i x p)
    (hx : x∈Ioo (0:ℝ) 1) (ne : x≠p) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        naturalConnector A D c YA YD x w.1 u 0=K.curve (i+w.2) 0 →
        naturalConnector A D c YA YD x w.1 u 1=K.curve (i+w.2) 1 →
        0 < ((x-p)*P.vertical 0)*
          (naturalConnector A D c YA YD x w.1 u 2-K.curve (i+w.2) 2) := by
  by_cases before : x<p
  · have side := natural_left_source_side (Y:=YA) (Z:=-P.vertical 0) A P J
      ⟨hx.1,before⟩ (neg_ne_zero.mpr P.exits)
    simp only [P.negative_sample] at side
    filter_upwards [side] with w h
    intro u xeq yeq
    simp only [naturalConnector,if_pos before] at xeq yeq ⊢
    have positive := mul_pos (sub_pos.mpr before) (h u xeq yeq)
    convert! positive using 1
    ring
  · have after : p<x := lt_of_le_of_ne (le_of_not_gt before) (Ne.symm ne)
    have side := natural_right_source_side (Y:=YD) (Z:=P.vertical 0) D P J
      ⟨after,hx.2⟩ P.exits
    simp only [P.positive_sample] at side
    filter_upwards [side] with w h
    intro u xeq yeq
    simp only [naturalConnector,if_neg before] at xeq yeq ⊢
    have positive := mul_pos (sub_pos.mpr after) (h u xeq yeq)
    convert! positive using 1
    ring

theorem favorable_natural_connector_side
    {K : AnalyticKnot} {a t c i p x YA YD : ℝ}
    (A : LateralHit K a 0 p) (D : LateralHit K t 1 p)
    (P : ApexHit K c p) (J : LateralHit K i x p)
    (hx : x∈Ioo (0:ℝ) 1) (ne : x≠p) (favorable : 0<P.vertical 0) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        naturalConnector A D c YA YD x w.1 u 0=K.curve (i+w.2) 0 →
        naturalConnector A D c YA YD x w.1 u 1=K.curve (i+w.2) 1 →
        0 < (x-p)*(naturalConnector A D c YA YD x w.1 u 2-K.curve (i+w.2) 2) := by
  filter_upwards [natural_connector_oriented_side A D P J hx ne] with w h
  intro u xeq yeq
  have positive := h u xeq yeq
  rw [mul_right_comm (x-p) (P.vertical 0),mul_comm] at positive
  exact (mul_pos_iff_of_pos_left favorable).mp positive

theorem adverse_natural_connector_side
    {K : AnalyticKnot} {a t c i p x YA YD : ℝ}
    (A : LateralHit K a 0 p) (D : LateralHit K t 1 p)
    (P : ApexHit K c p) (J : LateralHit K i x p)
    (hx : x∈Ioo (0:ℝ) 1) (ne : x≠p) (adverse : P.vertical 0<0) :
    ∀ᶠ w : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝 0),
      ∀ u : ℝ,
        naturalConnector A D c YA YD x w.1 u 0=K.curve (i+w.2) 0 →
        naturalConnector A D c YA YD x w.1 u 1=K.curve (i+w.2) 1 →
        (x-p)*(naturalConnector A D c YA YD x w.1 u 2-K.curve (i+w.2) 2)<0 := by
  filter_upwards [natural_connector_oriented_side A D P J hx ne] with w h
  intro u xeq yeq
  have positive := h u xeq yeq
  rw [mul_right_comm (x-p) (P.vertical 0),mul_comm] at positive
  rcases mul_pos_iff.mp positive with ⟨pos,_⟩|⟨_,negative⟩
  · exact False.elim ((not_lt_of_gt adverse) pos)
  · exact negative

end
end Trefoil.Cone
