import TrexagonCompat
import Trefoil.SectionB08
import Mathlib.Order.CompleteLatticeIntervals
import SplitBandMarkedContraction

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology Trefoil.SplitBand
open scoped Topology NNReal
open private rate rate_nonneg rate_lt_one weight displacement displacement_eq displacement_lip from SplitBandMarkedContraction
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private theorem push_inward {T : Set Space} (closed : IsClosed T) (existsT : T.Nonempty) :
    ∃ H : Space ≃ₜ Space, EqOn H id T ∧ (∀ x, ‖H x‖ ≤ ‖x‖) ∧
      ∀ x ∉ T, 0 < ‖x‖ → ‖H x‖ < ‖x‖ := by
  obtain ⟨G,_,_,act⟩ := small_displacement_motion (show (3/4:ℝ≥0)<1 by exact_mod_cast (show (3/4:ℝ)<1 by norm_num)) (displacement_lip T)
  have form (x : Space) : G 1 x = (1-rate T x) • x := by
    rw [act,displacement_eq]
    change x+(1:ℝ) • (-rate T x • x) = _
    module
  have normG (x : Space) : ‖G 1 x‖ = (1-rate T x)*‖x‖ := by
    rw [form,norm_smul,Real.norm_of_nonneg (sub_pos.mpr (rate_lt_one T x)).le]
  refine ⟨G 1,?_,?_,?_⟩
  · intro x h; simp [form,rate,weight,infDist_zero_of_mem h]
  · intro x; rw [normG]; exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (rate_nonneg T _))
  · intro x off pos
    have d := (closed.notMem_iff_infDist_pos existsT).mp off
    have w : 0 < weight T x := lt_min d zero_lt_one
    have step : 0 < rate T x := div_pos (mul_pos (by norm_num) w) (by positivity)
    rw [normG]
    exact mul_lt_of_lt_one_left pos (sub_lt_self _ step)

theorem single_crossing_of_connected_contact (f : Time → Space) (ef : IsEmbedding f)
    {r : ℝ} (rp : 0 < r) (lo : ‖f 0‖ < r) (hi : r < ‖f 1‖)
    (connected : IsPreconnected {t | ‖f t‖ = r})
    (T : Set Space) (compact : IsCompact T) (far : ∀ x ∈ T, r < ‖x‖) :
    ∃ (H : Space ≃ₜ Space) (c : Time), EqOn H id T ∧ (∀ x, ‖H x‖ ≤ ‖x‖) ∧
      ∀ t : Time, ‖H (f t)‖ = r ↔ t = c := by
  letI : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩
  let Z : Set Time := {t | ‖f t‖ = r}
  have cf := ef.continuous.norm
  have closedZ : IsClosed Z := isClosed_eq cf continuous_const
  have zr : Z.Nonempty := by
    obtain ⟨t,ht⟩ := intermediate_value_univ (0:Time) 1 cf ⟨lo.le,hi.le⟩
    exact ⟨t,ht⟩
  obtain ⟨c,hc,maxC⟩ := closedZ.isCompact.exists_isMaxOn zr (continuous_id.continuousOn : ContinuousOn id Z)
  change ‖f c‖ = r at hc
  have bound {u : Time} (inZ : u ∈ Z) : u ≤ c := maxC inZ
  have order : Set.OrdConnected Z := connected.ordConnected
  have before {t : Time} (s : t < c) : ‖f t‖ ≤ r := by
    by_contra! h
    obtain ⟨u,hu,atLevel⟩ := intermediate_value_Icc (show (0:Time) ≤ t from bot_le) cf.continuousOn ⟨lo.le,h.le⟩
    have inZ : t ∈ Z := order.out (show u ∈ Z from atLevel) (show c ∈ Z from hc) ⟨hu.2,s.le⟩
    exact h.ne' inZ
  let obstacle := T ∪ f '' Ici c
  have closed : IsClosed obstacle := (compact.union (isClosed_Ici.isCompact.image ef.continuous)).isClosed
  obtain ⟨H,fixed,down,strict⟩ := push_inward closed ⟨f c,Or.inr ⟨c,show c ≤ c from le_rfl,rfl⟩⟩
  refine ⟨H,c,fun x hx => fixed (Or.inl hx),down,?_⟩
  intro t
  rcases lt_or_ge t c with e|e
  · refine iff_of_false ?_ e.ne
    intro hit
    have level : ‖f t‖ = r := le_antisymm (before e) (hit ▸ down (f t))
    have off : f t ∉ obstacle := by
      rintro (inT|⟨v,vge,eq⟩)
      · exact (far _ inT).ne' level
      · exact (not_le_of_gt e) (ef.injective eq ▸ vge)
    exact (strict _ off (level.symm ▸ rp)).ne (hit.trans level.symm)
  · rw [fixed (Or.inr ⟨t,e,rfl⟩ : f t ∈ obstacle)]
    exact ⟨fun h => le_antisymm (bound h) e,fun h => h ▸ hc⟩

theorem single_crossing_either_order (f : Time → Space) (ef : IsEmbedding f)
    {r : ℝ} (rp : 0 < r) (order : (‖f 0‖ < r ∧ r < ‖f 1‖) ∨ (r < ‖f 0‖ ∧ ‖f 1‖ < r))
    (connected : IsPreconnected {t | ‖f t‖ = r})
    (T : Set Space) (compact : IsCompact T) (far : ∀ x ∈ T, r < ‖x‖) :
    ∃ (H : Space ≃ₜ Space) (c : Time), EqOn H id T ∧ (∀ x, ‖H x‖ ≤ ‖x‖) ∧
      ∀ t : Time, ‖H (f t)‖ = r ↔ t = c := by
  rcases order with h|h
  · exact single_crossing_of_connected_contact f ef rp h.1 h.2 connected T compact far
  · let R := unitInterval.symmHomeomorph
    have conn : IsPreconnected (R ⁻¹' {t | ‖f t‖ = r}) :=
      R.isPreconnected_preimage.mpr connected
    obtain ⟨H,c,fix,down,hit⟩ := single_crossing_of_connected_contact (f ∘ R)
      (ef.comp R.isEmbedding) rp (by simpa [R] using! h.2) (by simpa [R] using! h.1) conn T compact far
    refine ⟨H,R c,fix,down,fun t => ?_⟩
    have one : ‖H (f t)‖ = r ↔ R t = c := by simpa [R,Function.comp_def] using! hit (R t)
    exact one.trans R.apply_eq_iff_eq_symm_apply

theorem span_of_connected_edge (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {e : Bool} (standard : StandardBandSum S (J ∘ coord) A e) (W : Space ≃ₜ Space) {r : ℝ}
    (rp : 0 < r) (labels : ∀ b, range (A b) ⊆ side W r e b)
    (connected : IsPreconnected {t : Time | W (J (coord (t,0))) ∈ sphere 0 r}) :
    ∃ V : Space ≃ₜ Space, ∃ q : ℝ, (∀ b, range (A b) ⊆ side V q e b) ∧ Nonempty (Span (J ∘ coord) V q) := by
  let path (t : Time) := W (J (coord (t,0)))
  have ep : IsEmbedding path := W.isEmbedding.comp (standard.band_embedded.comp
    ((continuous_id.prodMk continuous_const).isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)).isEmbedding)
  let T := W '' range (A (!e))
  have out (x) (hx : x ∈ range (A (!e))) : r < ‖W x‖ := by
    have h := labels (!e) hx
    have ne : (!e) ≠ e := by cases e <;> decide
    simpa only [side,if_neg ne,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le] using! h
  have inn (x) (hx : x ∈ range (A e)) : ‖W x‖ < r := by
    simpa only [side,if_true,mem_preimage,mem_ball_zero_iff] using! labels e hx
  have tip (b : Bool) := (standard.short_sides b (MarkedCrossingChart.face b,0)).mpr rfl
  have first := inn _ (tip e)
  have last := out _ (tip (!e))
  have order : (‖path 0‖ < r ∧ r < ‖path 1‖) ∨ (r < ‖path 0‖ ∧ ‖path 1‖ < r) := by
    cases e
    · exact .inr ⟨last,first⟩
    · exact .inl ⟨first,last⟩
  obtain ⟨H,c,fix,down,single⟩ := single_crossing_either_order path ep rp order
    (by simpa only [mem_sphere_zero_iff_norm] using! connected) T
    ((isCompact_range (standard.circles_embedded (!e)).continuous).image W.continuous)
    (fun _ ⟨x,hx,eq⟩ => eq ▸ out x hx)
  let Q := W.trans H
  have newLabels (b : Bool) : range (A b) ⊆ side Q r e b := by
    intro x hx
    by_cases eq : b = e
    · subst b
      simpa only [side,if_true,mem_preimage,mem_ball_zero_iff,Q,Homeomorph.trans_apply] using!
        (down (W x)).trans_lt (inn _ hx)
    · have flip : b = !e := by cases b <;> cases e <;> simp_all
      have keep := fix (show W x ∈ T from ⟨x,flip ▸ hx,rfl⟩)
      simpa only [side,if_neg eq,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le,
        Q,Homeomorph.trans_apply,keep,id_eq] using out x (flip ▸ hx)
  have one (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖Q (J (z,0))‖ = r ↔ z = c.val := by
    simpa only [Q,Homeomorph.trans_apply,path,coord,Subtype.ext_iff] using! single ⟨z,hz⟩
  obtain ⟨V,q,lab,P,_,_,_⟩ := span_of_one_rail_hit J standard Q r newLabels c one
  exact ⟨V,q,lab,⟨P⟩⟩

end
end Trefoil.Tangle.BandTrim
