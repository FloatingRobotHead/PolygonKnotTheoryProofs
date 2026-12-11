import TrexagonCompat
import MarkedSpectatorComponents
import Trefoil.MovingFocusFourAttachments
import Trefoil.UniformProtectedEditPassage

namespace Trefoil.Tangle
open Set
noncomputable section

noncomputable def sweptCap (X A P : Space) (l : ℝ) : Set Space :=
  {x | ∃ b c : ℝ, 0≤b ∧ 0≤c ∧ l≤b+c ∧ b+c<1 ∧ x=X+b • (A-X)+c • (P-X)}

theorem mem_sweptCap_iff {X A P x : Space} {l H : ℝ} (high : H<1) :
    x∈sweptCap X A P l ↔ ∃ u∈Ioo H 1, x∈movingStrip X A P l u := by
  constructor
  · rintro ⟨b,c,bp,cp,low,short,rfl⟩
    let m := max (b+c) H
    have above : H≤m := le_max_right ..
    have «over» : b+c≤m := le_max_left ..
    have lt : m<1 := max_lt short high
    have bound : |c-b|≤b+c := abs_le.mpr ⟨by linarith,by linarith⟩
    refine ⟨(m+1)/2,⟨by linarith,by linarith⟩,(b+c,c-b),⟨⟨⟨low,by linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩⟩,bound⟩,?_⟩
    simp only [cornerArc,max_eq_right bound]
    rw [show (b+c-(c-b))/2=b by ring,show (b+c+(c-b))/2=c by ring]
  · rintro ⟨u,hu,⟨h,y⟩,⟨⟨hh,_⟩,bound⟩,rfl⟩
    obtain ⟨left,right⟩ := abs_le.mp bound
    refine ⟨(h-y)/2,(h+y)/2,by linarith,by linarith,by linarith [hh.1],by linarith [hh.2,hu.2],?_⟩
    simp [cornerArc,max_eq_right bound]

namespace MarkedCrossingChart
open OneHole OneHole.Extraction OneHole.Extraction.ProofBlocks
open private planeEdgeClear_iff plane_hit_on_arc from Trefoil.MovingFocusFourAttachments
variable {K : AnalyticKnot} {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def physicalCapRegion : Set Space :=
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  sweptCap X (K.curve E.a) P C.centralLowerFraction ∪ sweptCap X (K.curve E.b) Q C.centralLowerFraction

private theorem cap_in_attachment_sector : C.physicalCapRegion ⊆ C.attachmentSectors := by
  intro x hx
  rcases hx with h|h
  · obtain ⟨u,hu,hit⟩ := (mem_sweptCap_iff C.central_fraction_interval.2.2).mp h
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu.2,Or.inl (Or.inl hit)⟩⟩⟩
  · obtain ⟨u,hu,hit⟩ := (mem_sweptCap_iff C.central_fraction_interval.2.2).mp h
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu.2,Or.inr (Or.inl hit)⟩⟩⟩

theorem centralEditedExterior_eq_remainder : C.centralEditedExterior=C.centralRemainder := by
  classical
  apply Subset.antisymm (union_subset C.early_source_in_remainder C.late_source_in_remainder)
  rintro x (⟨s,hs,rfl⟩|spec)
  · have off := hs.2 C.i C.site
    rw [←E.D.editedSource_retained hs.2]
    by_cases early : s≤(E.D.cut C.i).1
    · exact Or.inl ⟨s,⟨hs.1.1,early⟩,rfl⟩
    · exact Or.inr ⟨s,⟨le_of_not_gt (fun late => off ⟨lt_of_not_ge early,late⟩),hs.1.2⟩,rfl⟩
  · obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp spec
    obtain ⟨ne,site⟩ := Finset.mem_erase.mp hj
    rcases lt_or_gt_of_ne ne with early|late
    · left
      rw [E.D.editedSource_early C.site]
      exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨site,early⟩,hit⟩)
    · right
      rw [E.D.editedSource_late C.site (E.times.2.1.trans E.times.2.2.1).le]
      exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨site,late⟩,hit⟩)

theorem capStripClear_iff_disjoint : CapStripClear C ↔ Disjoint C.physicalCapRegion C.centralRemainder := by
  rw [←C.centralEditedExterior_eq_remainder]
  constructor
  · intro all
    apply disjoint_left.mpr
    intro x active ext
    rcases active with early|late
    · obtain ⟨u,hu,hit⟩ := (mem_sweptCap_iff C.central_fraction_interval.2.2).mp early
      exact disjoint_left.mp (all u hu) (.inl hit) ext
    · obtain ⟨u,hu,hit⟩ := (mem_sweptCap_iff C.central_fraction_interval.2.2).mp late
      exact disjoint_left.mp (all u hu) (.inr hit) ext
  · intro clear u hu
    apply clear.mono_left
    intro x hx
    exact hx.elim (fun h => Or.inl ((mem_sweptCap_iff C.central_fraction_interval.2.2).mpr ⟨u,hu,h⟩))
      (fun h => Or.inr ((mem_sweptCap_iff C.central_fraction_interval.2.2).mpr ⟨u,hu,h⟩))

theorem capStripClear_plane_test :
    ∃ (N : Space →L[ℝ] ℝ) (d : ℝ) (hits : Finset ℝ), N≠0 ∧
      (∀ x∈C.physicalCapRegion, N x=d) ∧
      (∀ s, s∈hits ↔ s∈E.D.retainedParams E.b ∧ N (K.curve s)=d) ∧
      (CapStripClear C ↔ (∀ s∈hits, K.curve s∉C.physicalCapRegion) ∧
        ∀ j∈E.D.sites.erase C.i, planeEdgeClear N d C.physicalCapRegion
          (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2)) := by
  classical
  obtain ⟨N,d,nonzero,contains⟩ := C.attachment_plane
  have plane (x) (hx : x∈C.physicalCapRegion) := contains x (C.cap_in_attachment_sector hx)
  let S := {s ∈ E.D.retainedParams E.b | N (K.curve s)=d}
  have finite : S.Finite := (finite_plane_hits K E.nonplanar N nonzero d E.a E.b).subset (fun _ h => ⟨h.1.1,h.2⟩)
  refine ⟨N,d,finite.toFinset,nonzero,plane,fun _ => finite.mem_toFinset,?_⟩
  rw [C.capStripClear_iff_disjoint]
  constructor
  · intro dis
    refine ⟨?_,?_⟩
    · intro s hs cap
      exact disjoint_left.mp dis cap (.inl ⟨s,(finite.mem_toFinset.mp hs).1,rfl⟩)
    · intro j hj
      apply (planeEdgeClear_iff _ _ _ _ _ plane).mpr
      exact dis.mono_right (fun x hx => Or.inr (mem_iUnion₂.mpr ⟨j,hj,hx⟩))
  · rintro ⟨original,spectators⟩
    apply disjoint_left.mpr
    rintro x cap (⟨s,hs,rfl⟩|edges)
    · exact original s (finite.mem_toFinset.mpr ⟨hs,plane _ cap⟩) cap
    · obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp edges
      exact disjoint_left.mp ((planeEdgeClear_iff _ _ _ _ _ plane).mp (spectators j hj)) cap hit

end MarkedCrossingChart
end
end Trefoil.Tangle
