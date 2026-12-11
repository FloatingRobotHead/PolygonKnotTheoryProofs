import TrexagonCompat
import PhysicalSpectatorTransfer

namespace Trefoil.SpectatorEdit
open Set Filter Metric Topology OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
noncomputable section

variable {ι : Type*}

theorem choose_physical_spectator_balls {K : AnalyticKnot} {E : Event K}
    (M : MarkedCrossingChart E.toCrossingWindow) (s : ℝ) (H : Space ≃ₜ Space)
    (site : ι → ℝ) (sites : ∀ j, site j ∈ E.D.sites) (distinct : Function.Injective site)
    (outside : ∀ j, H (K.curve (site j)) ∉ range (M.box s ∘ chordBand (M.height s))) :
    ∃ radius : ι → ℝ, (∀ j, 0 < radius j) ∧
      (∀ j, MapsTo H.symm (closedBall (H (K.curve (site j))) (radius j)) (E.D.room (site j))) ∧
      (∀ j, Disjoint (closedBall (H (K.curve (site j))) (radius j))
        (range (M.box s ∘ chordBand (M.height s)))) ∧
      Pairwise (fun j k => Disjoint (closedBall (H (K.curve (site j))) (radius j))
        (closedBall (H (K.curve (site k))) (radius k))) := by
  let band := M.box s ∘ chordBand (M.height s)
  have cont : Continuous band := (M.box s).continuous.comp (by unfold chordBand; fun_prop)
  have choices (j : ι) : ∃ δ > (0:ℝ), closedBall (H (K.curve (site j))) δ ⊆
      H.symm ⁻¹' E.D.room (site j) ∩ (range band)ᶜ := by
    have ord := E.D.order (site j) (sites j)
    have mem := E.D.localArc (site j) (sites j)
      (show K.curve (site j) ∈ cutArc K (E.D.cut (site j)) from
        ⟨site j,⟨ord.2.1.le,ord.2.2.1.le⟩,rfl⟩)
    have op := ((E.D.openRoom (site j)).preimage H.symm.continuous).inter
      (isCompact_range cont).isClosed.isOpen_compl
    obtain ⟨r,rp,inside⟩ := Metric.isOpen_iff.mp op (H (K.curve (site j)))
      ⟨by change H.symm (H (K.curve (site j))) ∈ E.D.room (site j); rwa [H.symm_apply_apply],outside j⟩
    exact ⟨r/2,half_pos rp,(closedBall_subset_ball (half_lt_self rp)).trans inside⟩
  choose r rp room using choices
  refine ⟨r,rp,fun j _ hx => (room j hx).1,?_,?_⟩
  · exact fun j => disjoint_left.mpr (fun _ hx => (room j hx).2)
  · intro j k ne
    exact disjoint_left.mpr (fun _ hj hk => disjoint_left.mp
      (E.D.apart (sites j) (sites k) (fun eq => ne (distinct eq))) (room j hj).1 (room k hk).1)

variable [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

structure AtSlice {K : AnalyticKnot} {E : Event K} (M : MarkedCrossingChart E.toCrossingWindow) (s : ℝ)
    (P : Edits ι) : Prop where
  strands : range P.old ⊆ E.D.family s
  exhaust : E.D.family s ∩ P.rooms ⊆ range P.old
  inactive : Disjoint P.rooms (range (M.box s ∘ chordBand (M.height s)))

noncomputable def PhysicalConclusion {K : AnalyticKnot} {E : Event K} (M : MarkedCrossingChart E.toCrossingWindow)
    (s : ℝ) (P : Edits ι) (e : Bool) : Prop :=
  let f := fun b : Bool => P.replace ∘ M.smoothingCircle s b
  (∀ b, IsEmbedding (f b)) ∧
    bandSmoothing (M.box s ∘ chordBand (M.height s)) (P.editedKnot (E.D.family s)) =
      range (f e) ∪ range (f (!e)) ∧
    SphereSeparated (range (f e)) (range (f (!e)))

theorem physical_smoothing_split_after_protected_edits {K : AnalyticKnot} {E : Event K}
    (M : MarkedCrossingChart E.toCrossingWindow) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ (P : Edits ι) (e : Bool) {a l r b : ℝ} {G : GoodCut K}
      (cut : PrivateCut K a l r b G) (_ : ¬HasTrefoilHexagon K) {B C : Set Space},
      IsCompact B → IsCompact C →
      Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C) →
      Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C →
      ∀ H : Space ≃ₜ Space, H '' closedArc K a l = range (M.smoothingCircle s e) →
      H '' closedArc K r b = range (M.smoothingCircle s (!e)) →
      (∀ j, MapsTo H.symm (ball (P.center j) (P.radius j)) B ∨
        MapsTo H.symm (ball (P.center j) (P.radius j)) C) →
      AtSlice M s P → PhysicalConclusion M s P e := by
  filter_upwards [Edits.physical_smoothing_split_after_protected_edits (ι:=ι) M] with s applyEdits
  intro P e a l r b G cut noHex B C bC cC early late H left right rooms slice
  exact applyEdits P e _ _ _ _ H (protected_envelopes_split cut noHex bC cC early late)
    left right rooms slice.strands slice.exhaust slice.inactive

theorem aligned_physical_spectator_edits {K : AnalyticKnot} {E : Event K}
    (M : MarkedCrossingChart E.toCrossingWindow) {a t p ρ eps : ℝ}
    (anchor : a ∈ Ico (0:ℝ) 1) (hi : M.i ∈ physicalSites K a t)
    (loss : LocalizedLoss K a t M.i ρ E) (small : ρ ≤ eps)
    (aligned : Aligned (source K a t) (axis K a t))
    (hit : K.curve M.i - K.curve t = p • axis K a t)
    {z : Marks} {G : GoodCut K} (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G)
    (noHex : ¬HasTrefoilHexagon K) (safe : Protected K a t p eps z) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ (P : Edits ι) (e : Bool) (H : Space ≃ₜ Space),
      H '' closedArc K z.2.1 z.2.2 = range (M.smoothingCircle s e) →
      H '' closedArc K z.1.1 z.1.2 = range (M.smoothingCircle s (!e)) →
      ∀ site : ι → ℝ, (∀ j, site j ∈ E.D.sites ∧ site j ≠ M.i ∧
        MapsTo H.symm (ball (P.center j) (P.radius j)) (E.D.room (site j))) →
      AtSlice M s P → PhysicalConclusion M s P e := by
  have bound := actual_spectator_rooms anchor hi loss small aligned hit
  have sep := protected_envelopes_split_from_last cut noHex safe
  filter_upwards [Edits.physical_smoothing_split_after_protected_edits (ι:=ι) M] with s applyEdits
  intro P e H left right site matchRoom slice
  apply applyEdits P e _ _ _ _ H sep left right _ slice.strands slice.exhaust slice.inactive
  intro j
  obtain ⟨hj,ne,maps⟩ := matchRoom j
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact Or.inr (fun _ hx => (bound (site j) hj).2 lt (maps hx))
  · exact Or.inl (fun _ hx => (bound (site j) hj).1 gt (maps hx))

end
end Trefoil.SpectatorEdit
