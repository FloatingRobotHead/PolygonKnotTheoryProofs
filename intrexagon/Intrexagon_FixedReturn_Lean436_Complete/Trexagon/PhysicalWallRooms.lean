import TrexagonCompat
import PhysicalWallActiveCuts

namespace Trefoil.PhysicalWall
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology

private theorem normalized_site {K : AnalyticKnot} {a t j : ℝ} (hj : j∈physicalSites K a t) :
    ∃ x∈Ioo (0:ℝ) 1, K.curve j-K.curve t=x • axis K a t ∧
      (t-j)/(t-a) ∈ Ioo (0:ℝ) 1 ∧ source K a t ((t-j)/(t-a))=x • axis K a t := by
  have dp := sub_pos.mpr (hj.1.1.trans hj.1.2)
  have mark : (1-(t-j)/(t-a))*t+((t-j)/(t-a))*a=j := by field_simp [dp.ne'] <;> ring
  obtain ⟨x,hx,eq⟩ := hj.2
  have pure : K.curve j-K.curve t=(1-x) • axis K a t := by rw [eq]; unfold axis edge; module
  exact ⟨1-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,pure,
    ⟨div_pos (sub_pos.mpr hj.1.2) dp,(div_lt_one dp).mpr (by linarith [hj.1.1])⟩,
    by simpa [source,mark] using! pure⟩

theorem localized_spectator_rooms {K : AnalyticKnot} {a t i p ρ eps : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (hi : i∈physicalSites K a t) {E : Event K}
    (h : LocalizedLoss K a t i ρ E) (small : ρ≤eps)
    (order : Aligned (source K a t) (axis K a t))
    (cut : K.curve i-K.curve t=p • axis K a t) :
    ∀ j∈E.D.sites,
      (i < j → (fun x : Space => x-K.curve t) '' E.D.room j ⊆ cthickening eps (sites K a t (Ico 0 p))) ∧
      (j < i → (fun x : Space => x-K.curve t) '' E.D.room j ⊆ cthickening eps (sites K a t (Ioc p 1))) := by
  have span : t<a+1 := by rw [←h.anchor]; exact h.bracket.2.2.1.trans E.times.2.2.2.2.2
  have at' := hi.1.1.trans hi.1.2
  have dp := sub_pos.mpr at'
  have dn : axis K a t≠0 := sub_ne_zero.mpr (Cap.distinct_anchor K ha ⟨at',span⟩).symm
  obtain ⟨pi,hp,e,ui,uihit⟩ := normalized_site hi
  have eq := smul_left_injective ℝ dn (e.symm.trans cut)
  subst pi
  intro j hj
  have hjs := (h.sites j).mp hj
  obtain ⟨x,hx,pure,uj,ujhit⟩ := normalized_site hjs
  have room {I : Set ℝ} (mem : x∈I) :
      (fun z : Space => z-K.curve t) '' E.D.room j ⊆ cthickening eps (sites K a t I) := by
    rintro _ ⟨z,hz,rfl⟩
    apply mem_cthickening_of_dist_le _ (K.curve j-K.curve t) eps (sites K a t I)
      ⟨⟨x,mem,pure⟩,j,Ioo_subset_Icc_self hjs.1,rfl⟩
    rw [dist_sub_right]
    exact (h.support j hz).le.trans small
  have same : x=p → K.curve j=K.curve i := by
    intro xp
    have eq := pure.trans (xp ▸ cut.symm)
    exact sub_left_inj.mp eq
  have ord {r s : ℝ} (rs : r<s) : (t-s)/(t-a)<(t-r)/(t-a) := by
    apply (div_lt_div_iff_of_pos_right dp).mpr; linarith
  constructor
  · intro ij; apply room; refine ⟨hx.1.le,?_⟩
    rcases lt_trichotomy x p with lt|eq|lt
    · exact lt
    · exact (distinct_in_turn K ha hi.1.1.le ij (hjs.1.2.trans span) (same eq)).elim
    · exact ((not_lt_of_gt (ord ij)) (order _ (Ioo_subset_Icc_self ui) _ (Ioo_subset_Icc_self uj)
        _ (Ioo_subset_Icc_self hp) _ (Ioo_subset_Icc_self hx) uihit ujhit lt)).elim
  · intro ji; apply room; refine ⟨?_,hx.2.le⟩
    rcases lt_trichotomy p x with lt|eq|lt
    · exact lt
    · exact (distinct_in_turn K ha hjs.1.1.le ji (hi.1.2.trans span) (same eq.symm).symm).elim
    · exact ((not_lt_of_gt (ord ji)) (order _ (Ioo_subset_Icc_self uj) _ (Ioo_subset_Icc_self ui)
        _ (Ioo_subset_Icc_self hx) _ (Ioo_subset_Icc_self hp) ujhit uihit lt)).elim

end Trefoil.PhysicalWall
