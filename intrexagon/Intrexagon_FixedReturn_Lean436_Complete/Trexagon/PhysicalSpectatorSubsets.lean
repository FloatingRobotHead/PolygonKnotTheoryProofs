import TrexagonCompat
import PhysicalSpectatorAtCut
import SpectatorBallModels

namespace Trefoil.SpectatorEdit
open Set Filter Metric Topology OneHole OneHole.Extraction Tangle
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

noncomputable def Edits.select (P : Edits ι) (F : Finset ι) : Edits F where
  center j := P.center j.val
  radius j := P.radius j.val
  positive j := P.positive j.val
  apart _ _ ne := P.apart (fun eq => ne (Subtype.ext eq))
  old := P.old ∘ Prod.map Subtype.val id
  newPath := P.newPath ∘ Prod.map Subtype.val id
  oldEmb := P.oldEmb.comp (IsEmbedding.subtypeVal.prodMap (IsEmbedding.id))
  newEmb := P.newEmb.comp (IsEmbedding.subtypeVal.prodMap (IsEmbedding.id))
  endpoints j := P.endpoints j.val
  boundary j := P.boundary j.val
  interior j := P.interior j.val

private theorem old_in_closedBall (P : Edits ι) (j e u) :
    P.old (j,e,u) ∈ closedBall (P.center j) (P.radius j) := by
  by_cases h : u=0 ∨ u=1
  · exact sphere_subset_closedBall (P.boundary j e u h)
  · push_neg at h
    exact ball_subset_closedBall (P.interior j e u h.1 h.2).1

theorem AtSlice.of_room_traces {K : AnalyticKnot} {E : Event K} {M : MarkedCrossingChart E.toCrossingWindow}
    {s : ℝ} (P : Edits ι)
    (trace : ∀ j, E.D.family s ∩ closedBall (P.center j) (P.radius j) =
      range (fun v : Bool × Time => P.old (j,v)))
    (apart : ∀ j, Disjoint (ball (P.center j) (P.radius j))
      (range (M.box s ∘ chordBand (M.height s)))) : AtSlice M s P := by
  constructor
  · rintro _ ⟨⟨j,v⟩,rfl⟩
    have hm : P.old (j,v) ∈ E.D.family s ∩ closedBall (P.center j) (P.radius j) := by
      rw [trace j]
      exact ⟨v,rfl⟩
    exact hm.1
  · rintro x ⟨inK,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hm : x ∈ E.D.family s ∩ closedBall (P.center j) (P.radius j) :=
      ⟨inK,ball_subset_closedBall hj⟩
    rw [trace j] at hm
    obtain ⟨v,rfl⟩ := hm
    exact ⟨(j,v),rfl⟩
  · apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (apart j) hj hb

theorem AtSlice.select {K : AnalyticKnot} {E : Event K} {M : MarkedCrossingChart E.toCrossingWindow}
    {s : ℝ} {P : Edits ι} (h : AtSlice M s P) (F : Finset ι) :
    AtSlice M s (P.select F) := by
  have incl : (P.select F).rooms ⊆ P.rooms := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j.val,hj⟩
  refine ⟨?_,?_,h.inactive.mono_left incl⟩
  · rintro _ ⟨⟨j,v⟩,rfl⟩
    exact h.strands ⟨(j.val,v),rfl⟩
  · rintro x ⟨inK,inside⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp inside
    obtain ⟨⟨k,e,u⟩,rfl⟩ := h.exhaust ⟨inK,incl inside⟩
    have eq : k = j.val := by
      by_contra ne
      exact disjoint_left.mp (P.apart ne) (old_in_closedBall P k e u) (ball_subset_closedBall hj)
    subst k
    exact ⟨(j,e,u),rfl⟩

theorem all_protected_subsets_split {K : AnalyticKnot} {E : Event K} (M : MarkedCrossingChart E.toCrossingWindow) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ (P : Edits ι) (e : Bool) {a l r b : ℝ} {G : GoodCut K}
      (_ : PrivateCut K a l r b G) (_ : ¬HasTrefoilHexagon K) {B C : Set Space},
      IsCompact B → IsCompact C →
      Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C) →
      Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C →
      ∀ H : Space ≃ₜ Space, H '' closedArc K a l = range (M.smoothingCircle s e) →
      H '' closedArc K r b = range (M.smoothingCircle s (!e)) →
      (∀ j, MapsTo H.symm (ball (P.center j) (P.radius j)) B ∨
        MapsTo H.symm (ball (P.center j) (P.radius j)) C) →
      AtSlice M s P → ∀ F : Finset ι, PhysicalConclusion M s (P.select F) e := by
  classical
  have good := Filter.eventually_all.mpr (fun F : Finset ι =>
    physical_smoothing_split_after_protected_edits (ι:=F) M)
  filter_upwards [good] with s applyEdits
  intro P e a l r b G cut noHex B C bC cC early late H left right rooms slice F
  exact applyEdits F (P.select F) e cut noHex bC cC early late H left right
    (fun j => rooms j.val) (slice.select F)

end
end Trefoil.SpectatorEdit
