import TrexagonCompat
import SignedUnknotSeparator
import OrderedRailSeparator
import RadialRailSeparator

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
open private original_component_parts from Trefoil.B07RoundExterior
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

private theorem bool_flip {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem other_ne (b : Bool) : !b ≠ b := by cases b <;> decide

theorem span_from_weak_caps (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    (c : Time) (c0 : (0:Time) < c) (c1 : c < 1) (W : Space ≃ₜ Space) {r : ℝ} (rp : 0 < r)
    (extSides : ∀ e, S ∩ range (A e) ⊆ side W r i e)
    (hits : ∀ x ∈ S, ‖W x‖ = r ↔ x = J (coord (c,0)) ∨ x = J (coord (c,1)))
    (inner : ∀ u : Time, ‖W (J (coord (face i,u)))‖ ≤ r)
    (outer : ∀ u : Time, r ≤ ‖W (J (coord (face (!i),u)))‖) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e) ⊆ side V q i e) ∧
      Nonempty (Span (J ∘ coord) V q) := by
  let L (e : Bool) := W '' range (A e)
  let f (t : Time) := W (J (coord (t,0)))
  have cf : Continuous f := W.continuous.comp (std.band_embedded.continuous.comp
    (continuous_id.prodMk continuous_const))
  have compact (e) : IsCompact (L e) :=
    (isCompact_range (std.circles_embedded e).continuous).image W.continuous
  have weakIn : ∀ x ∈ L i, ‖x‖ ≤ r := by
    rintro _ ⟨x,hx,rfl⟩
    rcases (original_component_parts J std i ▸ hx) with a|⟨u,rfl⟩
    · exact (show ‖W x‖ < r by simpa [side] using! extSides i a).le
    · exact inner u
  have weakOut : ∀ x ∈ L (!i), r ≤ ‖x‖ := by
    rintro _ ⟨x,hx,rfl⟩
    rcases (original_component_parts J std (!i) ▸ hx) with a|⟨u,rfl⟩
    · exact (show r < ‖W x‖ by simpa [side,other_ne i] using! extSides (!i) a).le
    · exact outer u
  have apart : Disjoint (L i) (L (!i)) := by
    have dis : Disjoint (range (A i)) (range (A (!i))) := by
      cases i
      exacts [std.circles_disjoint,std.circles_disjoint.symm]
    exact dis.image W.injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨U,_,sub,near⟩ := rails
  have onS (t : Time) : J (coord (t,0)) ∈ S := (near _ (sub (t,0))).mpr (Or.inl rfl)
  have single (t : Time) : ‖f t‖ = r ↔ t = c := by
    change ‖W (J (coord (t,0)))‖ = r ↔ t = c
    rw [hits _ (onS t)]
    change (((J ∘ coord) (t,0) = (J ∘ coord) (c,0)) ∨ ((J ∘ coord) (t,0) = (J ∘ coord) (c,1))) ↔ _
    rw [std.band_embedded.injective.eq_iff,std.band_embedded.injective.eq_iff]
    simp
  have off (x) (hx : x ∈ range f) (eq : ‖x‖ = r) : x ∉ L i ∪ L (!i) := by
    obtain ⟨t,rfl⟩ := hx
    have tc := (single t).mp eq
    have none (e) : f t ∉ L e := by
      rintro ⟨z,hz,same⟩
      have same' : z = J (coord (t,0)) := W.injective same
      subst z
      have faceT := (std.short_sides e (t,0)).mp hz
      have ce : c = face e := tc.symm.trans faceT
      cases e
      exacts [c1.ne ce,c0.ne' ce]
    exact fun h => h.elim (none _) (none _)
  obtain ⟨H,ih,oh,mark⟩ := strictify_weak_marked_separator (compact i) (compact (!i)) (isCompact_range cf)
    rp weakIn weakOut apart off
  let Q := W.trans H
  have labels (e) : range (A e) ⊆ side Q 1 i e := by
    intro x hx
    by_cases ei : e = i
    · subst e
      simpa only [side,if_true,mem_preimage,Q,Homeomorph.trans_apply] using! ih (mem_image_of_mem W hx)
    · have opp := bool_flip ei
      have outside := oh (mem_image_of_mem W (opp ▸ hx))
      simpa only [side,if_neg ei,mem_preimage,Q,Homeomorph.trans_apply] using! outside
  have one (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖Q (J (z,0))‖ = 1 ↔ z = c.val := by
    let t : Time := ⟨z,hz⟩
    exact ((mark _ (mem_range_self t)).2.1.trans (single t)).trans Subtype.ext_iff
  obtain ⟨V,q,newLab,P,_,_,_⟩ := Trefoil.Tangle.BandTrim.span_of_one_rail_hit J std Q 1 labels c one
  exact ⟨V,q,newLab,⟨P⟩⟩

theorem signed_cut_or_cap_excursion (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    (c : Time) (c0 : (0:Time) < c) (c1 : c < 1) :
    ∃ (W : Space ≃ₜ Space) (r : ℝ), 0 < r ∧ (∀ e, S ∩ range (A e) ⊆ side W r i e) ∧
      (∀ x ∈ S, ‖W x‖ = r ↔ x = J (coord (c,0)) ∨ x = J (coord (c,1))) ∧
      ((∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e) ⊆ side V q i e) ∧ Nonempty (Span (J ∘ coord) V q)) ∨
        ∃ t : Time, 0 < t ∧ t < 1 ∧ (r < ‖W (J (coord (face i,t)))‖ ∨ ‖W (J (coord (face (!i),t)))‖ < r)) := by
  obtain ⟨W,r,rp,labels,hits⟩ := signed_exterior_separator J std rails c c0 c1
  refine ⟨W,r,rp,labels,hits,?_⟩
  by_cases bad : ∃ t : Time, r < ‖W (J (coord (face i,t)))‖ ∨ ‖W (J (coord (face (!i),t)))‖ < r
  · obtain ⟨t,ht⟩ := bad
    obtain ⟨U,_,sub,near⟩ := rails
    have tip (e) (v : Time) (hv : v = 0 ∨ v = 1) : J (coord (face e,v)) ∈ S ∩ range (A e) := by
      refine ⟨(near _ (sub (face e,v))).mpr ?_, (std.short_sides e _).mpr rfl⟩
      rcases hv with rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
    have interior : t ≠ 0 ∧ t ≠ 1 := by
      have off (hv : t = 0 ∨ t = 1) : False := by
        rcases ht with ins|out
        · have lt : ‖W (J (coord (face i,t)))‖ < r := by simpa [side] using! labels i (tip i t hv)
          exact lt_asymm lt ins
        · have gt : r < ‖W (J (coord (face (!i),t)))‖ := by simpa [side,other_ne i] using! labels (!i) (tip (!i) t hv)
          exact lt_asymm gt out
      exact ⟨fun h => off (.inl h),fun h => off (.inr h)⟩
    exact Or.inr ⟨t,lt_of_le_of_ne bot_le interior.1.symm,lt_of_le_of_ne le_top interior.2,ht⟩
  · exact Or.inl (span_from_weak_caps J std rails c c0 c1 W rp labels hits
      (fun t => le_of_not_gt fun h => bad ⟨t,.inl h⟩)
      (fun t => le_of_not_gt fun h => bad ⟨t,.inr h⟩))

end
end TrexagonTransfer
