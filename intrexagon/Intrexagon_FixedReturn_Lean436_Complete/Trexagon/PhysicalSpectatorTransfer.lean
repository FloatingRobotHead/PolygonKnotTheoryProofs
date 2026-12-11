import TrexagonCompat
import PhysicalSpectatorTangles
import PhysicalWallSplit
import MarkedChordBandTrace

namespace Trefoil.SpectatorEdit
open Set Filter Metric Topology OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private theorem in_sweep (o : Space) (S : Set Space) : S ⊆ AlignedCut.sweep o S := by
  intro x hx
  exact ⟨1,by simp,x,hx,by simp⟩

private theorem envelope_disjoint {o : Space} {S T B C : Set Space} (st : Disjoint S T)
    (bc : Disjoint (AlignedCut.sweep o B) (T ∪ C))
    (sc : Disjoint (AlignedCut.sweep o S) C) : Disjoint (S ∪ B) (T ∪ C) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨st,sc.mono_left (in_sweep o S)⟩,
    bc.mono_left (in_sweep o B)⟩

private theorem arc_nonempty (K : AnalyticKnot) (a b : ℝ) : (closedArc K a b).Nonempty :=
  ⟨K.curve b,Or.inr ⟨0,by simp,by simp [edge]⟩⟩

theorem protected_envelopes_split {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHex : ¬ HasTrefoilHexagon K)
    {B C : Set Space} (hb : IsCompact B) (hc : IsCompact C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C) :
    SphereSeparated (closedArc K a l ∪ B) (closedArc K r b ∪ C) :=
  protected_replacements_split cut noHex hb hc Subset.rfl Subset.rfl early late
    ((compact_source_loop ..).union hb) ((compact_source_loop ..).union hc)
    ((arc_nonempty ..).mono subset_union_left) (envelope_disjoint cut.disjointLoops early late)

theorem protected_envelopes_split_from_last {K : AnalyticKnot} {z : Marks} {G : GoodCut K}
    (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) (noHex : ¬ HasTrefoilHexagon K)
    {a t p eps : ℝ} (safe : Protected K a t p eps z) :
    SphereSeparated (closedArc K z.2.1 z.2.2 ∪ tube K a t (Ico 0 p) eps)
      (closedArc K z.1.1 z.1.2 ∪ tube K a t (Ioc p 1) eps) := by
  obtain ⟨early,late⟩ := actual_protection safe
  exact protected_replacements_split_from_last cut noHex (tube_compact ..) (tube_compact ..)
    Subset.rfl Subset.rfl early late
    ((compact_source_loop ..).union (tube_compact ..)) ((compact_source_loop ..).union (tube_compact ..))
    ((arc_nonempty ..).mono subset_union_left) (envelope_disjoint cut.disjointLoops.symm early late)

namespace Edits
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι] (P : Edits ι)

theorem surgery_image (band : Time × Time → Space) (T : Set Space)
    (apart : Disjoint P.rooms (range band)) :
    bandSmoothing band (P.replace '' T) = P.replace '' bandSmoothing band T := by
  have fixed {y} (hy : y ∈ range band) := P.fixed (fun h => disjoint_left.mp apart h hy)
  have member (x) : P.replace x ∈ range band ↔ x ∈ range band := by
    by_cases hx : x ∈ P.rooms
    · exact iff_of_false (fun h => disjoint_left.mp apart (P.stays hx) h)
        (fun h => disjoint_left.mp apart hx h)
    · rw [P.fixed hx]
  unfold bandSmoothing
  rw [image_union]
  congr 1
  · ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,miss⟩
      exact ⟨x,⟨hx,fun h => miss ((member x).2 h)⟩,rfl⟩
    · rintro ⟨x,⟨hx,miss⟩,rfl⟩
      exact ⟨⟨_,hx,rfl⟩,fun h => miss ((member x).1 h)⟩
  · ext y
    constructor
    · intro h
      exact ⟨y,h,fixed (image_subset_range _ _ h)⟩
    · rintro ⟨x,hx,rfl⟩
      rwa [fixed (image_subset_range _ _ hx)]

theorem separated_images {S T B C : Set Space} (sep : SphereSeparated (S ∪ B) (T ∪ C))
    (H : Space ≃ₜ Space) {L R : Set Space} (left : H '' S = L) (right : H '' T = R)
    (rooms : ∀ j, MapsTo H.symm (ball (P.center j) (P.radius j)) B ∨
                  MapsTo H.symm (ball (P.center j) (P.radius j)) C) :
    SphereSeparated (P.replace '' L) (P.replace '' R) := by
  obtain ⟨J,r,rp,inside,outside⟩ := sep
  let Q := H.symm.trans J
  let U := Q ⁻¹' ball (0:Space) r
  let V := Q ⁻¹' (closedBall (0:Space) r)ᶜ
  have apart : Disjoint U V := disjoint_left.mpr (fun _ hu hv => hv (ball_subset_closedBall hu))
  have sides (j) : ball (P.center j) (P.radius j) ⊆ U ∨ ball (P.center j) (P.radius j) ⊆ V :=
    (rooms j).elim (fun h => Or.inl (fun _ hx => inside (Or.inr (h hx))))
      (fun h => Or.inr (fun _ hx => outside (Or.inr (h hx))))
  have keepU : MapsTo P.replace U U := P.maps_side (fun j =>
    (sides j).imp_right (fun h => apart.symm.mono_left h))
  have keepV : MapsTo P.replace V V := P.maps_side (fun j =>
    (sides j).symm.imp_right (fun h => apart.mono_left h))
  refine ⟨Q,r,rp,?_,?_⟩
  · rw [←left]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply keepU
    change J (H.symm (H x)) ∈ ball (0:Space) r
    rw [H.symm_apply_apply]
    exact inside (Or.inl hx)
  · rw [←right]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply keepV
    change J (H.symm (H x)) ∉ closedBall (0:Space) r
    rw [H.symm_apply_apply]
    exact outside (Or.inl hx)

theorem physical_smoothing_split_after_protected_edits {K : AnalyticKnot} {E : Event K}
    (M : MarkedCrossingChart E.toCrossingWindow) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ (P : Edits ι) (e : Bool) (S T B C : Set Space) (H : Space ≃ₜ Space),
      SphereSeparated (S ∪ B) (T ∪ C) →
      H '' S = range (M.smoothingCircle s e) →
      H '' T = range (M.smoothingCircle s (!e)) →
      (∀ j, MapsTo H.symm (ball (P.center j) (P.radius j)) B ∨
            MapsTo H.symm (ball (P.center j) (P.radius j)) C) →
      range P.old ⊆ E.D.family s → E.D.family s ∩ P.rooms ⊆ range P.old →
      Disjoint P.rooms (range (M.box s ∘ chordBand (M.height s))) →
      let f := fun b : Bool => P.replace ∘ M.smoothingCircle s b
      (∀ b, IsEmbedding (f b)) ∧
      bandSmoothing (M.box s ∘ chordBand (M.height s)) (P.editedKnot (E.D.family s)) =
        range (f e) ∪ range (f (!e)) ∧ SphereSeparated (range (f e)) (range (f (!e))) := by
  filter_upwards [M.smoothingCircles_bandSurgery,
    M.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds] with s surgery traces
  intro P e S T B C H sep left right rooms oldIn covered apart
  have both : bandSmoothing (M.box s ∘ chordBand (M.height s)) (E.D.family s) =
      range (M.smoothingCircle s e) ∪ range (M.smoothingCircle s (!e)) := by
    cases e
    · exact surgery
    · simpa [union_comm] using! surgery
  refine ⟨?_,?_,?_⟩
  · intro b
    apply P.embeds (traces.1 b).1
    intro d
    let x := M.smoothingCircle s b d
    by_cases hx : x ∈ P.rooms
    · apply Or.inr
      apply covered
      refine ⟨?_,hx⟩
      have hs : x ∈ bandSmoothing (M.box s ∘ chordBand (M.height s)) (E.D.family s) := by
        rw [surgery]
        cases b
        · exact Or.inl (mem_range_self d)
        · exact Or.inr (mem_range_self d)
      rcases hs with h|h
      · exact h.1
      · exact (disjoint_left.mp apart hx (image_subset_range _ _ h)).elim
    · exact Or.inl hx
  · rw [← P.image_eq_edited oldIn covered,P.surgery_image _ _ apart,both,image_union]
    simp only [range_comp]
  · simpa only [range_comp] using! P.separated_images sep H left right rooms

end Edits
end
end Trefoil.SpectatorEdit
