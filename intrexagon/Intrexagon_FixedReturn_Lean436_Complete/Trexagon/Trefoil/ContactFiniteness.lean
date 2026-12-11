import TrexagonCompat
import Trefoil.ContactLimits
import Trefoil.TransverseContact

namespace Trefoil
open Set Filter
open scoped Topology

theorem compact_contact_window (K : AnalyticKnot) {a : ℝ} (ha : a ∈ Ico 0 1) :
    ∃ l r : ℝ, a<l ∧ r<a+1 ∧ {t ∈ Ioo a (a+1) | contact K a t} ⊆ Icc l r := by
  obtain ⟨l,L,start⟩ := Cap.all_starting_caps K a
  obtain ⟨r,R,finish⟩ := Cap.all_terminal_caps K ha
  refine ⟨l,r,L,R,?_⟩
  rintro t ⟨ht,c⟩
  exact ⟨le_of_not_gt (fun e => (start t ⟨ht.1,e⟩).2.1 c),
    le_of_not_gt (fun e => (finish t ⟨e,ht.2⟩).2.1 c)⟩

theorem finite_contact_closure_difference (K : AnalyticKnot) {a : ℝ} (ha : a ∈ Ico 0 1)
    (support : Exposed K a) :
    (closure {t ∈ Ioo a (a+1) | contact K a t} \ {t ∈ Ioo a (a+1) | contact K a t}).Finite := by
  obtain ⟨l,r,L,R,sub⟩ := compact_contact_window K ha
  apply (finite_endpoint_tangents K a a (a+1)).subset
  rintro t ⟨h,c⟩
  have w := (closure_minimal sub isClosed_Icc) h
  have ht : t ∈ Ioo a (a+1) := ⟨L.trans_le w.1,lt_of_le_of_lt w.2 R⟩
  exact ⟨Ioo_subset_Icc_self ht,(contact_or_tangent_of_mem_closure K ha support ht h).resolve_left
    (fun H => c ⟨ht,H⟩)⟩

theorem obstruction_at_accumulation (K : AnalyticKnot) {a b : ℝ} (ha : a ∈ Ico 0 1)
    (support : Exposed K a) (hb : b ∈ Ioo a (a+1))
    (acc : AccPt b (𝓟 {t ∈ Ioo a (a+1) | contact K a t})) :
    (endpointTangent K a b ∧ ¬oddRadialJet K a b) ∨ ∃ u ∈ Ioo a b, ∃ z ∈ Ioo (0:ℝ) 1,
      K.curve u=edge (K.curve a) (K.curve b) z ∧ ¬transverseHit K a b u := by
  have cluster : b ∈ closure {t ∈ Ioo a (a+1) | t ∈ ({b}ᶜ : Set ℝ) ∧ contact K a t} :=
    mem_closure_iff_frequently.mpr ((accPt_iff_frequently.mp acc).mono
      (fun _ ⟨ne,I,c⟩ => ⟨I,ne,c⟩))
  obtain ⟨u,hu,z,hz,E,cl⟩ | tang := lift_contact_limit K {b}ᶜ ha support hb cluster
  · right; refine ⟨u,hu,z,hz,E,?_⟩
    intro trans
    let p : Space := !₂[b,u,z]
    have iso := transverse_hit_isolated K (p := p) hz.1.ne' E trans
    obtain ⟨q,⟨ne,hit⟩,unique⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually iso).exists
    exact ne (congrArg (fun v : Space => v 0) (unique hit))
  · exact Or.inl tang

theorem finite_contacts_of_transverse_and_odd_tangencies (K : AnalyticKnot) {a : ℝ} (ha : a ∈ Ico 0 1)
    (support : Exposed K a)
    (tangentJets : ∀ b ∈ Ioo a (a+1), endpointTangent K a b → oddRadialJet K a b)
    (trans : ∀ b ∈ Ioo a (a+1), ∀ u ∈ Ioo a b, ∀ z ∈ Ioo (0:ℝ) 1,
      K.curve u=edge (K.curve a) (K.curve b) z → transverseHit K a b u) :
    {t ∈ Ioo a (a+1) | contact K a t}.Finite := by
  obtain ⟨l,r,L,R,sub⟩ := compact_contact_window K ha
  by_contra infiniteContacts
  obtain ⟨b,hb,acc⟩ := (show {t ∈ Ioo a (a+1) | contact K a t}.Infinite from
    infiniteContacts).exists_accPt_of_subset_isCompact isCompact_Icc sub
  have I : b ∈ Ioo a (a+1) := ⟨L.trans_le hb.1,lt_of_le_of_lt hb.2 R⟩
  obtain tang | ⟨u,hu,z,hz,E,deg⟩ := obstruction_at_accumulation K ha support I acc
  · exact tang.2 (tangentJets b I tang.1)
  · exact deg (trans b I u hu z hz E)

end Trefoil
