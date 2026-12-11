import TrexagonCompat
import Trefoil.CompletePrivateIdentification
import Trefoil.NearbyCubeSwitch

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing Tangle
open ProtectedCube
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

theorem compatible_private_surgeries (F : WallData K a t)
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) (ab : a<t) :
    ∃ (P : F.ProtectedCube) (m : P.RoomMargin), P.CompatiblePrivateLabels m ab := by
  obtain ⟨P,m,view,_,many⟩ := F.prepared_caps_with_heights kn free
  obtain ⟨guard⟩ := room_guard m
  refine ⟨P,m,?_⟩
  intro i
  obtain ⟨U,_⟩ := guard.inner i (view i)
  have ok := (P.source_order_near i ab).and ((P.chord_order_near i).and
    ((P.privateFacePoint_physical i).and (guarded_comparison ab (view i) guard U)))
  obtain ⟨z,⟨⟨A⟩,⟨C⟩,down,win⟩,src,ord,face,build⟩ := ((many i).and_eventually ok).exists
  obtain ⟨T⟩ := build A C down
  have tr := T.full_trace ab src ord win down face
  obtain ⟨W,r,rp,inside,outside⟩ := A.protection
  obtain ⟨f,ef,fim⟩ := circle_of_simple_closure K A.cut.order.1
    (by linarith [A.cut.order.2.1,A.cut.order.2.2.1,A.cut.order.2.2.2]) A.cut.firstSimple
  obtain ⟨g,eg,gim⟩ := circle_of_simple_closure K A.cut.order.2.2.1
    (by linarith [A.cut.order.1,A.cut.order.2.1,A.cut.order.2.2.2]) A.cut.secondSimple
  have lf : T.map '' closedArc K z.1.1 z.1.2=range (T.map ∘ f) := by rw [←fim,range_comp]
  have lg : T.map '' closedArc K z.2.1 z.2.2=range (T.map ∘ g) := by rw [←gim,range_comp]
  refine ⟨z,A.plane,W,r,A.cut,rp,inside,outside,T.map,T.map ∘ f,T.map ∘ g,
    T.map.isEmbedding.comp ef,T.map.isEmbedding.comp eg,?_,lf,lg,T.inverse_rooms ab⟩
  rw [←lf,←lg,←image_union,tr]

theorem ProtectedCube.CompatiblePrivateLabels.all_spectator_splits {F : WallData K a t}
    {P : F.ProtectedCube} {m : P.RoomMargin} {ab : a<t} (labels : P.CompatiblePrivateLabels m ab)
    (i : Fin P.index.m) : ∃ W : Space ≃ₜ Space, ∃ r>0, ∀ u : Fin P.index.m → Bool,
      (∀ j, j≠i → u j≠P.color i → P.site j∈F.later (P.site i)) →
      SeparatedSmoothing W r (P.surgery i u) := by
  obtain ⟨_,_,W,r,_,rp,ins,out,H,f,g,ef,eg,link,early,late,rooms⟩ := labels i
  have base := separatedSmoothing_of_source_labels H W ef eg link early late ins (fun _ hx => out (.inl hx))
  refine ⟨H.symm.trans W,r,rp,?_⟩
  intro u allowed
  rw [←P.diagram_surgery ab] at base ⊢
  apply (P.bandedDiagram ab).transfer i _ _ base
  intro j ne diff
  exact .inr (fun _ hx => out (.inr (rooms j (allowed j ne diff.symm) hx)))

end
end Trefoil.Nondevelopable.WallData

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Nondevelopable Chunk9 Tangle
open scoped Topology
open Nondevelopable.WallData.ProtectedCube
noncomputable section

theorem nondevelopable_canonical_splits : CanonicalSmoothingSplits := by
  intro K a t i kn free sel facts
  obtain ⟨D,rank,_⟩ := nondevelopable_data facts
  obtain ⟨F,_,_⟩ := D.nondevelopable_wallData sel.anchor sel.loss.in_source_turn.2 rank
  obtain ⟨P,m,labels⟩ := F.compatible_private_surgeries kn free sel.loss.in_source_turn.1
  refine ⟨F,P,?_⟩
  intro j
  obtain ⟨W,r,pos,split⟩ := labels.all_spectator_splits j
  exact ⟨W,r,pos,split _ (fun k _ changed => P.displaced_site_set j ▸ mem_image_of_mem P.site changed)⟩

theorem nondevelopable_nearby_switch_witnesses {K : AnalyticKnot} {a t i : ℝ}
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t) (P : F.ProtectedCube), ∀ j : Fin P.index.m,
      let u := before P.color (P.color j) j
      let bits := u ∘ P.index.returned.symm
      let S := P.surgery j u
      ∃ (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned j)) (W : Space ≃ₜ Space) (r : ℝ),
        0<r ∧ SeparatedSmoothing W r S ∧
        (∀ h : ℝ, |h|<1/4 → bandSmoothing (M.box ∘ chordBand h) (M.passage bits h)=S) ∧
        ((∀ᶠ h in 𝓝[≠] (0:ℝ), IsUnknot (M.passage bits h) → Nonempty (PhysicalBandSphereData M.box h S)) →
          P.switchStatus j) := by
  obtain ⟨F,P,split⟩ := nondevelopable_canonical_splits K a t i kn free sel facts
  refine ⟨F,P,?_⟩
  intro j
  obtain ⟨W,r,rp,sep⟩ := split j
  obtain ⟨M,trace,compare⟩ := P.canonical_status_of_nearby_spheres sel.loss.in_source_turn.1 j
  exact ⟨M,W,r,rp,sep,trace,fun spheres => compare ⟨W,r,rp,sep⟩ (fun _ _ _ _ => spheres)⟩

theorem nondevelopable_paths_from_nearby_spheres {K : AnalyticKnot} {a t i : ℝ}
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t) (P : F.ProtectedCube)
      (M : ∀ j, P.boxes.OrdinaryCubeChart P.index (P.index.returned j))
      (W : Fin P.index.m → Space ≃ₜ Space) (r : Fin P.index.m → ℝ),
      (∀ j, let u := before P.color (P.color j) j
        0<r j ∧ SeparatedSmoothing (W j) (r j) (P.surgery j u) ∧
        ∀ h : ℝ, |h|<1/4 → bandSmoothing ((M j).box ∘ chordBand h)
          ((M j).passage (u ∘ P.index.returned.symm) h)=P.surgery j u) ∧
      ((∀ j, let u := before P.color (P.color j) j
        ∀ᶠ h in 𝓝[≠] (0:ℝ), IsUnknot ((M j).passage (u ∘ P.index.returned.symm) h) →
          Nonempty (PhysicalBandSphereData (M j).box h (P.surgery j u))) →
        NondevelopableStatusPaths K a t) := by
  obtain ⟨F,P,witness⟩ := nondevelopable_nearby_switch_witnesses kn free sel facts
  choose M W r pos split trace status using witness
  exact ⟨F,P,M,W,r,fun j => ⟨pos j,split j,trace j⟩,
    fun spheres => P.status_paths_of_switches sel.loss (fun j => status j (spheres j))⟩

theorem nondevelopable_status_paths_of_spanning {K : AnalyticKnot} {a t i : ℝ}
    (spheres : SplitResolutionSpanningSpheres)
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    NondevelopableStatusPaths K a t := by
  obtain ⟨_,P,sw⟩ := physical_switches_of_split_and_spanning nondevelopable_canonical_splits spheres
    K a t i kn free sel facts
  exact P.status_paths_of_switches sel.loss sw

theorem nondevelopable_status_supply_of_spanning (spheres : SplitResolutionSpanningSpheres) :
    NondevelopableStatusSupply :=
  status_supply_of_physical_switches (physical_switches_of_split_and_spanning nondevelopable_canonical_splits spheres)

theorem manuscript_of_split_resolution_spanning_spheres (spheres : SplitResolutionSpanningSpheres) :
    Manuscript.ManuscriptClaim :=
  manuscript_of_canonical_splits_and_spanning nondevelopable_canonical_splits spheres

end
end Trefoil.OneHole.Extraction.ProofBlocks
