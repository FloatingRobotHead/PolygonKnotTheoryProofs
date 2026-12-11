import TrexagonCompat
import Trefoil.ResolutionRoomTransfer
import PhysicalSpectatorTransfer

namespace Trefoil.Tangle
open Set Metric Topology
noncomputable section

theorem separatedSmoothing_of_source_labels (H J : Space ≃ₜ Space) {r : ℝ}
    {A B S : Set Space} {f g : AddCircle (3:ℝ) → Space}
    (ef : IsEmbedding f) (eg : IsEmbedding g) (trace : S = range f ∪ range g)
    (first : H '' A = range f) (second : H '' B = range g)
    (inside : MapsTo J A (ball 0 r)) (outside : MapsTo J B (closedBall 0 r)ᶜ) :
    SeparatedSmoothing (H.symm.trans J) r S := by
  refine ⟨f,g,ef,eg,trace,?_,?_⟩
  · rw [←first]
    rintro _ ⟨x,hx,rfl⟩
    simpa only [Homeomorph.trans_apply,H.symm_apply_apply] using! inside hx
  · rw [←second]
    rintro _ ⟨x,hx,rfl⟩
    simpa only [Homeomorph.trans_apply,H.symm_apply_apply] using! outside hx

end
end Trefoil.Tangle

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Metric Topology Filter OneHole OneHole.Extraction CylinderGluing Tangle
open scoped Topology
open private band_solid band_face_of_outside face_independent band_source band_return sourceRail returnRail
  from Trefoil.PhysicalSwitchSurgery
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)

noncomputable def bandedDiagram (ab : a<t) : BandedDiagram P.index.m where
  exterior := ⋃ k, range (P.boxes.baseExterior P.index k)
  room := fun j => openCylinder (P.boxes.data (P.index.returned j)).model.box 0 1
  solid := fun j => F.solidBox (P.boxes.data (P.index.returned j))
  opened j := (P.boxes.data (P.index.returned j)).model.box.isOpenMap _ (isOpen_Ioo.prod isOpen_ball)
  contained _ := image_mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  apart := fun _ _ h => P.boxes.disjoint (fun eq => h (P.index.returned.injective eq))
  band := fun j => P.boxes.switchBand (P.index.returned j)
  embeds := fun j => P.boxes.switchBand_embedding (P.index.returned j)
  bandIn := fun j => band_solid P.boxes (P.index.returned j)
  offRoom := fun j => band_face_of_outside P.boxes (P.index.returned j)
  ends := fun j => face_independent P.boxes (P.index.returned j)
  exteriorOff := by
    intro j
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨k,z,rfl⟩ := mem_iUnion.mp hx
    rw [←P.boxes.movingEdge_base P.index k z]
    exact (P.boxes.movingExterior_outside P.index ab P.short P.lower P.upper).self_of_nhds k z _

theorem diagram_resolves (ab : a<t) (u : Fin P.index.m → Bool) :
    (P.bandedDiagram ab).resolve u = P.resolve u := by
  let B := P.boxes
  have pair (j : Fin P.index.m) :
      range ((P.bandedDiagram ab).rails j (u j)) =
        range (strand (B.data (P.index.returned j)).model.box 0 1 (sourceRail B (P.index.returned j))) ∪
        range (strand (B.data (P.index.returned j)).model.box 0 1 (returnRail (u j))) := by
    ext x
    constructor
    · rintro ⟨⟨b,z⟩,rfl⟩
      cases b
      · exact .inl ⟨z,(band_source B _ _ z).symm⟩
      · exact .inr ⟨z,(band_return B _ _ z).symm⟩
    · rintro (⟨z,rfl⟩ | ⟨z,rfl⟩)
      · exact ⟨(false,z),band_source B _ _ z⟩
      · exact ⟨(true,z),band_return B _ _ z⟩
  apply congrArg (fun X => (P.bandedDiagram ab).exterior ∪ X)
  ext x
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨P.index.returned j,?_⟩
    rw [pair] at hj
    simpa only [Equiv.symm_apply_apply] using! hj
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨k,rfl⟩ := P.index.returned.surjective j
    refine mem_iUnion.mpr ⟨k,?_⟩
    rw [pair]
    simpa only [Equiv.symm_apply_apply] using! hj

theorem diagram_surgery (ab : a<t) (i : Fin P.index.m) (u : Fin P.index.m → Bool) :
    (P.bandedDiagram ab).surgery i u = P.surgery i u := by
  unfold Tangle.BandedDiagram.surgery surgery
  rw [P.diagram_resolves]
  rfl

theorem surgery_spectator_traces (ab : a<t) (i j : Fin P.index.m) (ne : j ≠ i)
    (u : Fin P.index.m → Bool) :
    let D := P.bandedDiagram ab
    range (D.rails j (u j)) ⊆ P.surgery i u ∧
    P.surgery i u ∩ D.room j ⊆ range (D.rails j (u j)) ∧
    Disjoint (D.room j) (range (P.boxes.switchBand (P.index.returned i) (u i))) := by
  simpa only [←P.diagram_surgery ab] using! (P.bandedDiagram ab).spectator_traces i j ne u

theorem private_sphere_for_all_spectators (ab : a<t) (i : Fin P.index.m)
    (knotted : ¬IsUnknot (range K.curve)) (noHex : ¬HasTrefoilHexagon K) :
    ∃ ε > 0, ∃ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), ∃ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
      ∃ (J : Space ≃ₜ Space) (r : ℝ), 0<r ∧
        ∀ (H : Space ≃ₜ Space) (f g : AddCircle (3:ℝ) → Space),
          IsEmbedding f → IsEmbedding g →
          P.surgery i (fun _ => P.color i) = range f ∪ range g →
          H '' closedArc K z.1.1 z.1.2 = range f →
          H '' closedArc K z.2.1 z.2.2 = range g →
          (∀ j, P.site j ∈ F.later (P.site i) →
            MapsTo H.symm ((P.bandedDiagram ab).room j) (cthickening ε (K.curve '' F.later (P.site i)))) →
          (∀ u : Fin P.index.m → Bool,
            (∀ j, j ≠ i → u j ≠ P.color i → P.site j ∈ F.later (P.site i)) →
            SeparatedSmoothing (H.symm.trans J) r (P.surgery i u)) ∧
          (let u := before P.color (P.color i) i
           let v := after P.color (P.color i) i
           P.surgery i u = P.surgery i v ∧
             SeparatedSmoothing (H.symm.trans J) r (P.surgery i u) ∧
             SeparatedSmoothing (H.symm.trans J) r (P.surgery i v)) := by
  obtain ⟨ε,ep,freq⟩ := F.protected_private_spheres (P.index.returned i).property knotted noHex
  refine ⟨ε,ep,freq.mono ?_⟩
  rintro z ⟨G,cut,J,r,rp,inside,outside⟩
  refine ⟨G,cut,J,r,rp,?_⟩
  intro H f g ef eg trace left right rooms
  have base := separatedSmoothing_of_source_labels H J ef eg trace left right inside
    (fun _ hx => outside (.inl hx))
  have transfer (u : Fin P.index.m → Bool)
      (allowed : ∀ j, j ≠ i → u j ≠ P.color i → P.site j ∈ F.later (P.site i)) :
      SeparatedSmoothing (H.symm.trans J) r (P.surgery i u) := by
    rw [←P.diagram_surgery ab] at base ⊢
    apply (P.bandedDiagram ab).transfer i _ _ base
    intro j ne changeBit
    exact .inr (fun _ hx => outside (.inr (rooms j (allowed j ne changeBit.symm) hx)))
  have leftCorner := transfer (before P.color (P.color i) i) (fun j _ changed =>
    P.displaced_site_set i ▸ mem_image_of_mem P.site changed)
  have equal := (P.common_surgery_and_recovery ab i).2.2.1
  exact ⟨transfer,equal,leftCorner,equal ▸ leftCorner⟩

end
end Trefoil.Nondevelopable.WallData.ProtectedCube

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Metric Topology Tangle
noncomputable section

theorem ordered_split_from_envelopes {n : ℕ} (D : BandedDiagram n)
    (i : Fin n) (w : Fin n → Bool) {A L B C : Set Space}
    (separated : SphereSeparated (A ∪ B) (L ∪ C))
    (H : Space ≃ₜ Space) (f g : AddCircle (3:ℝ) → Space)
    (ef : IsEmbedding f) (eg : IsEmbedding g)
    (trace : D.surgery i w = range f ∪ range g)
    (left : H '' A = range f) (right : H '' L = range g)
    (rooms : ∀ j, i<j → MapsTo H.symm (D.room j) B ∨ MapsTo H.symm (D.room j) C) :
    ∃ (W : Space ≃ₜ Space) (ρ : ℝ), 0<ρ ∧
      ∀ u v : Fin n → Bool, u i ≠ v i →
        (∀ j, j ≠ i → u j = v j) →
        (∀ j, u j ≠ w j → j ≠ i → i.val < j.val) →
        D.surgery i u = D.surgery i v ∧
          SeparatedSmoothing W ρ (D.surgery i u) ∧ SeparatedSmoothing W ρ (D.surgery i v) := by
  obtain ⟨J,ρ,pos,inside,outside⟩ := separated
  let W := H.symm.trans J
  have base : SeparatedSmoothing W ρ (D.surgery i w) :=
    separatedSmoothing_of_source_labels H J ef eg trace left right
      (fun _ h => inside (.inl h)) (fun _ h => outside (.inl h))
  refine ⟨W,ρ,pos,?_⟩
  intro u v _ off order
  have equal := D.common_surgery i off
  have first : SeparatedSmoothing W ρ (D.surgery i u) := by
    apply D.transfer i w u base
    intro j ne diff
    exact (rooms j (order j diff.symm ne)).imp
      (fun h _ hx => inside (.inr (h hx))) (fun h _ hx => outside (.inr (h hx)))
  exact ⟨equal,first,equal ▸ first⟩

theorem stationary_ordered_spectator_split {n : ℕ} (D : BandedDiagram n)
    (i : Fin n) (w : Fin n → Bool) {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    {B C : Set Space} (compactB : IsCompact B) (compactC : IsCompact C)
    (moving : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (fixed : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C)
    (H : Space ≃ₜ Space) (f g : AddCircle (3:ℝ) → Space)
    (ef : IsEmbedding f) (eg : IsEmbedding g)
    (trace : D.surgery i w = range f ∪ range g)
    (left : H '' closedArc K a l = range f) (right : H '' closedArc K r b = range g)
    (rooms : ∀ j, i<j → MapsTo H.symm (D.room j) B ∨ MapsTo H.symm (D.room j) C) :
    ∃ (W : Space ≃ₜ Space) (ρ : ℝ), 0<ρ ∧
      ∀ u v : Fin n → Bool, u i ≠ v i →
        (∀ j, j ≠ i → u j = v j) →
        (∀ j, u j ≠ w j → j ≠ i → i.val < j.val) →
        D.surgery i u = D.surgery i v ∧
          SeparatedSmoothing W ρ (D.surgery i u) ∧ SeparatedSmoothing W ρ (D.surgery i v) := by
  exact ordered_split_from_envelopes D i w (SpectatorEdit.protected_envelopes_split cut noHex
    compactB compactC moving fixed) H f g ef eg trace left right rooms

theorem stationary_ordered_split_at_protected_marks {n : ℕ} (D : BandedDiagram n)
    (i : Fin n) (w : Fin n → Bool) {K : AnalyticKnot} {a t p ε : ℝ} {z : Marks} {G : GoodCut K}
    (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) (noHex : ¬HasTrefoilHexagon K)
    (safe : PhysicalWall.Protected K a t p ε z)
    (H : Space ≃ₜ Space) (f g : AddCircle (3:ℝ) → Space)
    (ef : IsEmbedding f) (eg : IsEmbedding g)
    (trace : D.surgery i w = range f ∪ range g)
    (left : H '' closedArc K z.2.1 z.2.2 = range f) (right : H '' closedArc K z.1.1 z.1.2 = range g)
    (rooms : ∀ j, i<j → MapsTo H.symm (D.room j) (PhysicalWall.tube K a t (Ico 0 p) ε) ∨ MapsTo H.symm (D.room j) (PhysicalWall.tube K a t (Ioc p 1) ε)) :
    ∃ (W : Space ≃ₜ Space) (ρ : ℝ), 0<ρ ∧
      ∀ u v : Fin n → Bool, u i ≠ v i →
        (∀ j, j ≠ i → u j = v j) →
        (∀ j, u j ≠ w j → j ≠ i → i.val < j.val) →
        D.surgery i u = D.surgery i v ∧
          SeparatedSmoothing W ρ (D.surgery i u) ∧ SeparatedSmoothing W ρ (D.surgery i v) := by
  exact ordered_split_from_envelopes D i w
    (SpectatorEdit.protected_envelopes_split_from_last cut noHex safe)
    H f g ef eg trace left right rooms

end
end Trefoil.OneHole.Extraction.ProofBlocks
