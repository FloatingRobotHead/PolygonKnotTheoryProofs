import TrexagonCompat
import PhysicalWallCoordinates
import ReversePrivateProtection

namespace Trefoil.PhysicalWall
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private edited_loop_properties in_own_sweep from RestoreSpectators
open private inverted_of_unaligned from PhysicalWallTransition

noncomputable def EverySpectatorEditSplits (K : AnalyticKnot) (i : ℝ) (E : Event K) (z : Marks) : Prop :=
  ∀ F J : Finset ℝ, (∀ j ∈ F, j∈E.D.sites ∧ i < j) → (∀ j ∈ J, j∈E.D.sites ∧ j < i) →
    SphereSeparated (multiShortcut K z.2.1 z.2.2 F E.D.cut) (multiShortcut K z.1.1 z.1.2 J E.D.cut)

theorem every_spectator_edit_splits {K : AnalyticKnot} {a t i p ρ eps : ℝ} {E : Event K}
    (ha : a∈Ico (0:ℝ) 1) (hi : i∈physicalSites K a t) (loc : LocalizedLoss K a t i ρ E)
    (small : ρ≤eps) (order : Aligned (source K a t) (axis K a t))
    (cut : K.curve i-K.curve t=p • axis K a t) {z : Marks} (safe : Protected K a t p eps z)
    {G : GoodCut K} (privateCut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G)
    (noHexagon : ¬HasTrefoilHexagon K) : EverySpectatorEditSplits K i E z := by
  intro F J f j
  obtain ⟨early,late⟩ := actual_protection safe
  have rooms := actual_spectator_rooms ha hi loc small order cut
  obtain ⟨sc,sn,moving⟩ := edited_loop_properties K z.2.1 z.2.2 F E.D.cut (tube K a t (Ico 0 p) eps)
    (fun k hk => (E.D.localEdge k (f k hk).1).trans ((rooms k (f k hk).1).1 (f k hk).2))
  obtain ⟨tc,_,stationary⟩ := edited_loop_properties K z.1.1 z.1.2 J E.D.cut (tube K a t (Ioc p 1) eps)
    (fun k hk => (E.D.localEdge k (j k hk).1).trans ((rooms k (j k hk).1).2 (j k hk).2))
  have bc := early.mono_left (in_own_sweep _ _)
  have lc := late.mono_left (in_own_sweep _ _)
  have apart := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨privateCut.disjointLoops.symm,lc⟩,bc⟩
  exact protected_replacements_split_from_last privateCut noHexagon (tube_compact ..) (tube_compact ..)
    moving stationary early late sc tc sn (apart.mono moving stationary)

theorem knotted_active_split (K : AnalyticKnot) (knotted : ¬ IsUnknot (range K.curve))
    (noHexagon : ¬ HasTrefoilHexagon K) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a∈Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ t, contact K a t ∧
      ∃ i∈physicalSites K a t, ∃ p∈Ioo (0:ℝ) 1,
        K.curve i-K.curve t=p • axis K a t ∧
        (Inverted (source K a t) (axis K a t) ∨
          ∃ eps>0, ∀ ρ>0, ∃ᶠ z : Marks in 𝓝 ((a,i),(i,t)),
            ∃ E : Event K, LocalizedLoss K a t i ρ E ∧
              dist z ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b))<ρ ∧
              (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
              Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z) := by
  obtain ⟨a,ha,avoid,ex,t,physical,i,hi,p,hp,hit,frequent,alternatives⟩ :=
    knotted_active_cuts K knotted skip small
  refine ⟨a,ha,avoid,ex,t,physical,i,hi,p,hp,hit,?_⟩
  by_cases inv : Inverted (source K a t) (axis K a t)
  · exact Or.inl inv
  obtain ⟨eps,ep,good⟩ := alternatives.resolve_left inv
  have ord : Aligned (source K a t) (axis K a t) := by
    by_contra notOrd
    obtain ⟨z,E,loc,_⟩ := (frequent 1 one_pos).exists
    have span : t<a+1 := by rw [←loc.anchor]; exact loc.bracket.2.2.1.trans E.times.2.2.2.2.2
    exact inv (inverted_of_unaligned (sub_ne_zero.mpr (Cap.distinct_anchor K ha ⟨hi.1.1.trans hi.1.2,span⟩).symm) notOrd)
  refine Or.inr ⟨eps,ep,?_⟩
  intro ρ rp
  apply (good (min ρ eps) (lt_min rp ep)).mono
  rintro z ⟨⟨E,loc,near,G,cut⟩,safe⟩
  exact ⟨E,loc.mono (min_le_left ..),near.trans_le (min_le_left ..),⟨G,cut⟩,safe,
    every_spectator_edit_splits ha hi loc (min_le_right ..) ord hit safe cut noHexagon⟩

end Trefoil.PhysicalWall
