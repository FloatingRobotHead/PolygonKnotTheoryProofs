import TrexagonCompat
import TransferInterface
import Trefoil.RecenteredRailHit
import Trefoil.StandardRailSpan

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

theorem Span.lower_hit {B : Time × Time → Space} {W : Space ≃ₜ Space} {r : ℝ}
    (P : Span B W r) (z : Time) :
    W (B (z,0))∈sphere 0 r ↔ z=(P.arc 0).1 := by
  rw [P.hit]
  constructor
  · rintro ⟨u,eq⟩
    have rail : (P.arc u).2=0 := congrArg Prod.snd eq
    have ez : u=0 := by
      by_contra nz
      by_cases endpt : u=1
      · subst u
        exact one_ne_zero (P.finish.symm.trans rail)
      · have h := (P.interior u nz endpt).1
        rw [rail] at h
        exact (lt_irrefl 0) h
    subst u
    exact (congrArg Prod.fst eq).symm
  · rintro rfl
    exact ⟨0,Prod.ext rfl P.start⟩

theorem regularize_labelled_rail (J : (ℝ × ℂ) ≃ₜ Space) (W : Space ≃ₜ Space)
    (A : Bool → Set Space) (e : Bool) {r : ℝ} (c : Time)
    (compact : ∀ b, IsCompact (A b))
    (labels : ∀ b, A b⊆side W r e b)
    (tips : ∀ b, J ((MarkedCrossingChart.face b).val,0)∈A b)
    (hits : ∀ z∈Icc (0:ℝ) 1, ‖W (J (z,0))‖=r ↔ z=c.val) :
    ∃ (V : Space ≃ₜ Space) (d s : ℝ) (L : (ℝ × ℂ) →L[ℝ] ℝ),
      0<d ∧ s∈Ioo (0:ℝ) 1 ∧ (∀ b, A b⊆side V d e b) ∧
      (∀ z∈Icc (0:ℝ) 1, ‖V (J (z,0))‖=d ↔ z=s) ∧
      HasStrictFDerivAt (fun p => ‖V (J p)‖) L (s,0) ∧ L (1,0)≠0 := by
  have ne : (!e)≠e := by cases e <;> decide
  have inn (x) (hx : x∈A e) : ‖W x‖<r := by
    simpa only [side,if_true,mem_preimage,mem_ball_zero_iff] using! labels e hx
  have out (x) (hx : x∈A (!e)) : r<‖W x‖ := by
    simpa only [side,if_neg ne,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le] using! labels (!e) hx
  have order : (‖W (J (0,0))‖<r ∧ r<‖W (J (1,0))‖) ∨ (r<‖W (J (0,0))‖ ∧ ‖W (J (1,0))‖<r) := by
    have i := inn _ (tips e)
    have o := out _ (tips (!e))
    cases e
    · exact .inr ⟨o,i⟩
    · exact .inl ⟨i,o⟩
  have no0 : ‖W (J (0,0))‖≠r := order.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have no1 : ‖W (J (1,0))‖≠r := order.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hc : c.val∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne c.property.1
    (fun h => no0 ((hits 0 ⟨le_rfl,zero_le_one⟩).mpr h)),lt_of_le_of_ne c.property.2
    (fun h => no1 ((hits 1 ⟨zero_le_one,le_rfl⟩).mpr h.symm))⟩
  obtain ⟨V,d,s,L,dp,hs,ins,outs,one,der,t⟩ := transverse_rail_of_topological_hit J W
    (compact (!e)) hc hits order inn out
  refine ⟨V,d,s,L,dp,hs,?_,one,der,t⟩
  intro b x hx
  by_cases eq : b=e
  · subst b
    simpa only [side,if_true,mem_preimage,mem_ball_zero_iff] using! ins x hx
  · have flip : b=(!e) := by cases b <;> cases e <;> simp_all
    simpa only [side,if_neg eq,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le] using!
      outs x (flip ▸ hx)

theorem span_of_one_rail_hit (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {e : Bool} (standard : StandardBandSum S (J ∘ coord) A e) (W : Space ≃ₜ Space) (r : ℝ)
    (labels : ∀ b, range (A b)⊆side W r e b) (c : Time)
    (hits : ∀ z ∈ Icc (0:ℝ) 1, ‖W (J (z,0))‖ = r ↔ z = c.val) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ b, range (A b)⊆side V q e b) ∧
      ∃ Q : Span (J ∘ coord) V q, ∃ L : (ℝ × ℂ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun p => ‖V (J p)‖) L ((Q.arc 0).1.val,0) ∧ L (1,0)≠0 := by
  have compact (b) := isCompact_range (standard.circles_embedded b).continuous
  have tips (b) : J ((MarkedCrossingChart.face b).val,0)∈range (A b) := by
    simpa [coord] using! (standard.short_sides b (MarkedCrossingChart.face b,0)).mpr rfl
  obtain ⟨V,q,s,L,_,hs,lab,one,der,t⟩ := regularize_labelled_rail J W (fun b => range (A b))
    e c compact labels tips hits
  let T := range (A false) ∪ range (A true)
  have member (b) {x : Space} (hx : x∈range (A b)) : x∈T := by
    cases b
    · exact .inl hx
    · exact .inr hx
  have clear (z u v : Time) (p : J (coord (z,u))∈T) : V (J (coord (z,v)))∉sphere 0 q := by
    have same (b) (h : J (coord (z,u))∈range (A b)) : V (J (coord (z,v)))∉sphere 0 q :=
      side_misses (lab b ((standard.short_sides b (z,v)).mpr ((standard.short_sides b (z,u)).mp h)))
    exact p.elim (same false) (same true)
  obtain ⟨H,Q,D,fix,reg,trans⟩ := standard_span_of_transverse_rail J V
    ((compact false).union (compact true)).isClosed ⟨A false 0,.inl (mem_range_self _)⟩ hs clear one der t
  refine ⟨H,q,?_,Q,D,reg,trans⟩
  intro b x hx
  have hold := fix (member b hx)
  unfold side at *
  by_cases eq : b=e
  · simpa only [if_pos eq,mem_preimage,hold] using! (show V x∈ball 0 q by simpa [eq] using! lab b hx)
  · simpa only [if_neg eq,mem_preimage,hold] using!
      (show V x∈(closedBall 0 q)ᶜ by simpa [eq] using! lab b hx)

theorem regularize_standard_span (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {e : Bool} (standard : StandardBandSum S (J ∘ coord) A e) (W : Space ≃ₜ Space) (r : ℝ)
    (labels : ∀ b, range (A b)⊆side W r e b) (P : Span (J ∘ coord) W r) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ b, range (A b)⊆side V q e b) ∧
      ∃ Q : Span (J ∘ coord) V q, ∃ L : (ℝ × ℂ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun p => ‖V (J p)‖) L ((Q.arc 0).1.val,0) ∧ L (1,0)≠0 := by
  apply span_of_one_rail_hit J standard W r labels (P.arc 0).1
  intro z hz
  simpa [coord,mem_sphere_zero_iff_norm,Subtype.ext_iff] using! P.lower_hit ⟨z,hz⟩

end
end Trefoil.Tangle.BandTrim

namespace TrexagonTransfer
open Trefoil.Tangle.BandTrim

theorem b08_span_upgrade : B08SpanUpgrade := by
  intro J S A e standard _ W r labels P
  obtain ⟨V,q,lab,Q,L,der,trans⟩ := regularize_standard_span J standard W r labels P
  exact ⟨V,q,lab,Q,L,der,fun h => trans (by rw [h]; rfl)⟩

theorem standardRegularSpan_of_B07 (b07 : B07SpanSupply) : StandardRegularSpan :=
  standardRegularSpan_of_parts b07 b08_span_upgrade

end TrexagonTransfer
