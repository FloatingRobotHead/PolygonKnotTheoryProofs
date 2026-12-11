import TrexagonCompat
import Trefoil.Planarity

namespace Trefoil
open Set Filter
open scoped Topology

theorem generic_contact_compactness (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      IsCompact {t ∈ Ioo a (a+1) | contact K a t} ∧
      (∀ b, AccPt b (𝓟 {t ∈ Ioo a (a+1) | contact K a t}) →
        ∃ u ∈ Ioo a b, ∃ z ∈ Ioo (0:ℝ) 1,
          K.curve u=edge (K.curve a) (K.curve b) z ∧ ¬transverseHit K a b u) := by
  obtain ⟨bad,fin,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K np)
  refine ⟨bad,fin,?_⟩
  intro a ha avoid support
  let C := {t ∈ Ioo a (a+1) | contact K a t}
  obtain ⟨l,r,L,R,sub⟩ := compact_contact_window K ha
  have inside {b} (h : b ∈ closure C) : b ∈ Ioo a (a+1) :=
    let w := closure_minimal sub isClosed_Icc h
    ⟨L.trans_le w.1,lt_of_le_of_lt w.2 R⟩
  have closed : IsClosed C := by
    apply closure_subset_iff_isClosed.mp
    intro b h
    obtain ⟨u,hu,z,hz,E,_⟩ | ⟨tang,noJet⟩ :=
      lift_contact_limit K univ ha support (inside h) (by simpa [C] using! h)
    · exact ⟨inside h,u,hu,z,hz,E⟩
    · exact (noJet (jets a ha avoid b (inside h) tang)).elim
  refine ⟨isCompact_Icc.of_isClosed_subset closed sub,?_⟩
  intro b acc
  have I := inside (mem_closure_iff_frequently.mpr ((accPt_iff_frequently.mp acc).mono (fun _ h => h.2)))
  exact (obstruction_at_accumulation K ha support I acc).resolve_left (fun ⟨t,j⟩ => j (jets a ha avoid b I t))

theorem generic_finite_of_degenerate_isolated (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      (∀ b ∈ Ioo a (a+1), ∀ u ∈ Ioo a b, ∀ z ∈ Ioo (0:ℝ) 1,
        K.curve u=edge (K.curve a) (K.curve b) z → ¬transverseHit K a b u →
        ∀ᶠ s in 𝓝 b, s ∈ Ioo a (a+1) → contact K a s → s=b) →
      {t ∈ Ioo a (a+1) | contact K a t}.Finite := by
  obtain ⟨bad,fin,F⟩ := generic_contact_compactness K np
  refine ⟨bad,fin,?_⟩
  intro a ha good sup isolate
  obtain ⟨comp,deg⟩ := F a ha good sup
  by_contra inf
  obtain ⟨b,hb,acc⟩ := (show {t ∈ Ioo a (a+1) | contact K a t}.Infinite from inf
    ).exists_accPt_of_subset_isCompact comp (Subset.rfl)
  obtain ⟨u,hu,z,hz,E,D⟩ := deg b acc
  obtain ⟨s,⟨ne,I,c⟩,isol⟩ := ((accPt_iff_frequently.mp acc).and_eventually (isolate b hb.1 u hu z hz E D)).exists
  exact ne (isol I c)

end Trefoil
