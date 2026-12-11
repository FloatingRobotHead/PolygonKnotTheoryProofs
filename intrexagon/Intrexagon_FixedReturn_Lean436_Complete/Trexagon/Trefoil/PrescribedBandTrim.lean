import TrexagonCompat
import Trefoil.BandCornerGerms

namespace Trefoil.Tangle
open Set Filter Metric Topology
open scoped Topology
noncomputable section

namespace BandTrim

noncomputable def axial (a b : ℝ) (ab : a < b) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun p := (a+(b-a)*p.1,p.2)
  invFun p := ((p.1-a)/(b-a),p.2)
  left_inv := by
    rintro ⟨z,y⟩
    refine Prod.ext ?_ rfl
    dsimp
    field_simp [ne_of_gt (sub_pos.mpr ab)] <;> ring
  right_inv := by
    rintro ⟨z,y⟩
    refine Prod.ext ?_ rfl
    dsimp
    field_simp [ne_of_gt (sub_pos.mpr ab)] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def coord (q : Time × Time) : ℝ × ℂ := (q.1.val,(q.2.val:ℂ))

noncomputable def inset (a b : Time) (ab : a<b) (z : Time) : Time :=
  ⟨a.val+(b.val-a.val)*z.val, by
    have h : 0≤b.val-a.val := sub_nonneg.mpr (le_of_lt ab)
    exact ⟨add_nonneg a.property.1 (mul_nonneg h z.property.1),by
      have hz := mul_le_mul_of_nonneg_left z.property.2 h
      linarith [b.property.2]⟩⟩

theorem inset_bounds (a b : Time) (ab : a<b) (z : Time) :
    a ≤ inset a b ab z ∧ inset a b ab z≤b := by
  have h : 0≤b.val-a.val := sub_nonneg.mpr (le_of_lt ab)
  change a.val≤a.val+(b.val-a.val)*z.val ∧ a.val+(b.val-a.val)*z.val≤b.val
  exact ⟨le_add_of_nonneg_right (mul_nonneg h z.property.1),by
    have hz := mul_le_mul_of_nonneg_left z.property.2 h
    linarith⟩

theorem axial_coord (a b : Time) (ab : a<b) (q : Time × Time) :
    axial a.val b.val ab (coord q)=coord (inset a b ab q.1,q.2) := rfl

noncomputable def band (B : Time × Time → Space) (a b : Time) (ab : a<b) (q : Time × Time) : Space :=
  B (inset a b ab q.1,q.2)

end BandTrim

namespace MarkedCrossingChart
open BandTrim
variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

theorem prescribed_inset_neighborhood :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ a b : Time, 0<a → ∀ ab : a<b, b<1 →
      let B := band (C.box s ∘ chordBand (C.height s)) a b ab
      ∃ (J : (ℝ × ℂ) ≃ₜ Space) (U : Set (ℝ × ℂ)), IsOpen U ∧
        (∀ q, coord q∈U ∧ J (coord q)=B q) ∧
        (∀ p∈U, J p∈E.D.family s ↔ p.2=0 ∨ p.2=1) ∧
        ∀ p∈U, J p∈bandSmoothing B (E.D.family s) ↔
          ((p.2=0 ∨ p.2=1) ∧ p.1∉Icc (0:ℝ) 1) ∨
          ((p.1=0 ∨ p.1=1) ∧ ∃ u : Time, p.2=(u.val:ℂ)) := by
  filter_upwards [C.standard_band_away_from_corners] with s hs
  obtain ⟨hk,V,op,rect,good,rails⟩ := hs
  intro a b ha ab hb
  let A := axial a.val b.val ab
  let J := A.trans (C.continuedBandBox s hk)
  let U := A ⁻¹' V
  let B := band (C.box s ∘ chordBand (C.height s)) a b ab
  have rect' (q : Time × Time) : J (coord q)=B q := rect (inset a b ab q.1,q.2)
  have rails' (p : ℝ × ℂ) (hp : p∈U) : J p∈E.D.family s ↔ p.2=0 ∨ p.2=1 :=
    rails (A p) hp
  refine ⟨J,U,op.preimage A.continuous,?_,rails',local_surgery_coordinates rfl J U rect' rails'⟩
  intro q
  refine ⟨(good (inset a b ab q.1,q.2)).2 (.inl ⟨?_,?_⟩),rect' q⟩
  · exact ne_of_gt (lt_of_lt_of_le ha (inset_bounds a b ab q.1).1)
  · exact ne_of_lt (lt_of_le_of_lt (inset_bounds a b ab q.1).2 hb)

end MarkedCrossingChart
end
end Trefoil.Tangle
