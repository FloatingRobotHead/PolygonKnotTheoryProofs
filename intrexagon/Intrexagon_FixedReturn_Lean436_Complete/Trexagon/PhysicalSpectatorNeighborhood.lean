import TrexagonCompat
import PhysicalSpectatorSubsets
import MarkedChordSplitNeighborhood

namespace Trefoil.SpectatorEdit
open Set Filter Metric Topology OneHole OneHole.Extraction Tangle PhysicalWall
open scoped Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

theorem Edits.preserves_sphere_sides (P : Edits ι) (Q : Space ≃ₜ Space) (r : ℝ)
    (rooms : ∀ j, MapsTo Q (ball (P.center j) (P.radius j)) (ball 0 r) ∨
      MapsTo Q (ball (P.center j) (P.radius j)) (closedBall 0 r)ᶜ) :
    MapsTo P.replace (Q ⁻¹' ball 0 r) (Q ⁻¹' ball 0 r) ∧
      MapsTo P.replace (Q ⁻¹' (closedBall 0 r)ᶜ) (Q ⁻¹' (closedBall 0 r)ᶜ) := by
  let U := Q ⁻¹' ball (0 : Space) r
  let V := Q ⁻¹' (closedBall (0 : Space) r)ᶜ
  have apart : Disjoint U V := disjoint_left.mpr
    (fun _ hu hv => hv (ball_subset_closedBall hu))
  have sides (j) : ball (P.center j) (P.radius j) ⊆ U ∨
      ball (P.center j) (P.radius j) ⊆ V := rooms j
  exact ⟨P.maps_side (fun j =>
    (sides j).imp_right (fun h => apart.symm.mono_left h)),
    P.maps_side (fun j =>
      (sides j).symm.imp_right (fun h => apart.mono_left h))⟩

theorem Edits.replaced_ranges_on_sides {A D : Type*} (P : Edits ι)
    (Q : Space ≃ₜ Space) (r : ℝ)
    (rooms : ∀ j, MapsTo Q (ball (P.center j) (P.radius j)) (ball 0 r) ∨
      MapsTo Q (ball (P.center j) (P.radius j)) (closedBall 0 r)ᶜ)
    (f : A → Space) (g : D → Space)
    (left : MapsTo Q (range f) (ball 0 r))
    (right : MapsTo Q (range g) (closedBall 0 r)ᶜ) :
    MapsTo Q (range (P.replace ∘ f)) (ball 0 r) ∧
      MapsTo Q (range (P.replace ∘ g)) (closedBall 0 r)ᶜ := by
  obtain ⟨keepU, keepV⟩ := P.preserves_sphere_sides Q r rooms
  constructor
  · rintro _ ⟨u, rfl⟩
    exact keepU (left (mem_range_self u))
  · rintro _ ⟨u, rfl⟩
    exact keepV (right (mem_range_self u))

theorem fixed_sphere_all_physical_subsets {K : AnalyticKnot} {E : Event K}
    (M : MarkedCrossingChart E.toCrossingWindow) (Q : Space ≃ₜ Space) (r : ℝ) (rp : 0 < r)
    (first : MapsTo Q (M.componentTrace E.b false) (ball 0 r))
    (second : MapsTo Q (M.componentTrace E.b true) (closedBall 0 r)ᶜ) :
    ∃ δ > 0, ∀ s : ℝ, dist s E.b < δ → s ≠ E.b → ∀ P : Edits ι,
      (∀ j, MapsTo Q (ball (P.center j) (P.radius j)) (ball 0 r) ∨
        MapsTo Q (ball (P.center j) (P.radius j)) (closedBall 0 r)ᶜ) →
      AtSlice M s P → ∀ F : Finset ι,
        PhysicalConclusion M s (P.select F) false ∧
        MapsTo Q (range ((P.select F).replace ∘ M.smoothingCircle s false)) (ball 0 r) ∧
        MapsTo Q (range ((P.select F).replace ∘ M.smoothingCircle s true)) (closedBall 0 r)ᶜ := by
  classical
  have ordinary := M.fixed_sphere_near_event Q r first second
  have traces := M.smoothingCircles_trace
  have surgery := eventually_nhdsWithin_iff.mp M.smoothingCircles_bandSurgery
  have near := ordinary.and (traces.and surgery)
  obtain ⟨δ, dp, valid⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ, dp, ?_⟩
  intro s close noncentral P rooms slice F
  obtain ⟨sides, tr, surgery⟩ := valid close
  have sur := surgery noncentral
  have left : MapsTo Q (range (M.smoothingCircle s false)) (ball 0 r) := by
    rw [(tr.1 false).2]
    exact sides.1
  have right : MapsTo Q (range (M.smoothingCircle s true)) (closedBall 0 r)ᶜ := by
    rw [(tr.1 true).2]
    exact sides.2.1
  let P' := P.select F
  have subSlice := slice.select F
  have subRooms (j : F) : MapsTo Q
      (ball ((P.select F).center j) ((P.select F).radius j)) (ball 0 r) ∨
      MapsTo Q (ball ((P.select F).center j) ((P.select F).radius j))
        (closedBall 0 r)ᶜ := rooms j.val
  obtain ⟨editedLeft, editedRight⟩ := P'.replaced_ranges_on_sides Q r subRooms
    (M.smoothingCircle s false) (M.smoothingCircle s true) left right
  refine ⟨⟨?_, ?_, ⟨Q, r, rp, editedLeft, editedRight⟩⟩, editedLeft, editedRight⟩
  · intro b
    apply P'.embeds (tr.1 b).1
    intro d
    let x := M.smoothingCircle s b d
    by_cases hx : x ∈ P'.rooms
    · apply Or.inr
      apply subSlice.exhaust
      refine ⟨?_, hx⟩
      have hs : x ∈ bandSmoothing (M.box s ∘ chordBand (M.height s)) (E.D.family s) := by
        rw [sur]
        cases b
        · exact Or.inl (mem_range_self d)
        · exact Or.inr (mem_range_self d)
      rcases hs with h | h
      · exact h.1
      · exact (disjoint_left.mp subSlice.inactive hx (image_subset_range _ _ h)).elim
    · exact Or.inl hx
  · rw [← P'.image_eq_edited subSlice.strands subSlice.exhaust,
      P'.surgery_image _ _ subSlice.inactive, sur, image_union]
    simp only [range_comp]
    rfl

theorem protected_central_smoothing_all_subsets {K : AnalyticKnot} {E : Event K}
    (M : MarkedCrossingChart E.toCrossingWindow) {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHex : ¬ HasTrefoilHexagon K)
    {B C : Set Space} (bC : IsCompact B) (cC : IsCompact C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C)
    (H : Space ≃ₜ Space)
    (left : H '' closedArc K a l = M.componentTrace E.b false)
    (right : H '' closedArc K r b = M.componentTrace E.b true) :
    ∃ (Q : Space ≃ₜ Space) (R δ : ℝ), 0 < R ∧ 0 < δ ∧
      ∀ s : ℝ, dist s E.b < δ → s ≠ E.b → ∀ P : Edits ι,
        (∀ j, MapsTo H.symm (ball (P.center j) (P.radius j)) B ∨
          MapsTo H.symm (ball (P.center j) (P.radius j)) C) →
        AtSlice M s P → ∀ F : Finset ι,
          PhysicalConclusion M s (P.select F) false ∧
          MapsTo Q (range ((P.select F).replace ∘ M.smoothingCircle s false)) (ball 0 R) ∧
          MapsTo Q (range ((P.select F).replace ∘ M.smoothingCircle s true)) (closedBall 0 R)ᶜ := by
  obtain ⟨J, R, rp, inside, outside⟩ := protected_envelopes_split cut noHex bC cC early late
  let Q := H.symm.trans J
  have first : MapsTo Q (M.componentTrace E.b false) (ball 0 R) := by
    rw [← left]
    rintro _ ⟨x, hx, rfl⟩
    change J (H.symm (H x)) ∈ ball (0 : Space) R
    rw [H.symm_apply_apply]
    exact inside (Or.inl hx)
  have second : MapsTo Q (M.componentTrace E.b true) (closedBall 0 R)ᶜ := by
    rw [← right]
    rintro _ ⟨x, hx, rfl⟩
    change J (H.symm (H x)) ∉ closedBall (0 : Space) R
    rw [H.symm_apply_apply]
    exact outside (Or.inl hx)
  obtain ⟨δ, dp, all⟩ := fixed_sphere_all_physical_subsets (ι := ι) M Q R rp first second
  refine ⟨Q, R, δ, rp, dp, ?_⟩
  intro s close noncentral P rooms slice F
  apply all s close noncentral P _ slice F
  intro j
  exact (rooms j).imp
    (fun h _ hx => inside (Or.inr (h hx)))
    (fun h _ hx => outside (Or.inr (h hx)))

end
end Trefoil.SpectatorEdit
