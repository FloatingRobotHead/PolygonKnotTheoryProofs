import TrexagonCompat
import Trefoil.SharedPhysicalBandReduction
import RegularGeneralFinite

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction Tangle
open scoped Topology
open private finite_positive_lower from RegularGeneralFinite
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

structure ProtectedCube.RoomMargin {F : WallData K a t} (P : F.ProtectedCube) where
  distance : ℝ
  positive : 0<distance
  width : Fin P.index.m → ℝ
  width_pos : ∀ i, 0<width i
  inside : ∀ i j, P.site j∈F.later (P.site i) → ∀ x∈F.solidBox (P.boxes.data (P.index.returned j)),
    ∀ y : Space, dist y x≤distance → y∈cthickening (width i) (K.curve '' F.later (P.site i))
  cuts : ∀ i : Fin P.index.m, ∃ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), ∃ G : GoodCut K,
    PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧ SphereSeparated (closedArc K z.1.1 z.1.2)
      (closedArc K z.2.1 z.2.2 ∪ cthickening (width i) (K.curve '' F.later (P.site i)))

theorem cube_with_room_margin (F : WallData K a t)
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ P : F.ProtectedCube, Nonempty P.RoomMargin := by
  classical
  let S := Site (K:=K) (a:=a) (d:=t)
  obtain ⟨E⟩ := F.ordered_sites
  letI : Fintype S := Fintype.ofEquiv (Fin E.m) E.returned
  choose ε ep cuts using fun j : S => F.protected_private_spheres j.property kn free
  obtain ⟨d,dp,lower⟩ := finite_positive_lower ε ep
  let m := d/3
  have mp : 0<m := by dsimp [m]; linarith
  let G := (a+1-t)/4
  have gp : 0<G := by dsimp [G]; linarith [F.turn]
  have short : t+G<a-G+1 := by dsimp [G]; linarith [F.turn]
  let room (j : S) := ball (K.curve j.val) m
  obtain ⟨B⟩ := F.simultaneous_boxes short
    (fun j hj => ⟨(sub_lt_self _ gp).trans hj.1.1,hj.1.2.trans (lt_add_of_pos_right _ gp)⟩)
    room (fun _ => isOpen_ball) (fun _ => mem_ball_self mp)
  have thick (i j : S) (later : j.val∈F.later i.val) {x : Space} (bx : x∈F.solidBox (B.data j))
      {y : Space} (near : dist y x≤m) : y∈cthickening (ε i) (K.curve '' F.later i.val) := by
    have inner : x∈ball (K.curve j.val) m := (B.exhaustive j).2.2.2.2.2.1 bx
    apply closedBall_subset_cthickening (mem_image_of_mem K.curve later) _
    rw [mem_closedBall]; have bound := mem_ball.mp inner
    have tri := dist_triangle y x (K.curve j.val)
    dsimp [m] at bound near; linarith [lower i]
  have protection (i : Fin E.m) : ∃ᶠ z : Marks in 𝓝 ((a,(E.returned i).val),((E.returned i).val,t)),
      ∃ H : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 H ∧
        SphereSeparated (closedArc K z.1.1 z.1.2)
          (closedArc K z.2.1 z.2.2 ∪ ⋃ (j : S) (_ : j.val∈F.later (E.returned i).val), F.solidBox (B.data j)) := by
    apply (cuts (E.returned i)).mono
    rintro z ⟨H,cut,W,r,rp,ins,out⟩
    refine ⟨H,cut,W,r,rp,ins,?_⟩
    rintro x (ho|boxes)
    · exact out (.inl ho)
    · obtain ⟨j,later,bx⟩ := mem_iUnion₂.mp boxes
      exact out (.inr (thick _ j later bx (by simpa using! mp.le : dist x x≤m)))
  let P : F.ProtectedCube := ⟨a-G,t+G,short,(sub_lt_self _ gp).le,lt_add_of_pos_right _ gp,room,B,E,protection⟩
  exact ⟨P,⟨⟨m,mp,fun i => ε (E.returned i),fun i => ep _,fun i j later x bx y near =>
    thick _ _ later bx near,fun i => cuts (E.returned i)⟩⟩⟩

theorem ProtectedCube.RoomMargin.inverse_rooms {F : WallData K a t} {P : F.ProtectedCube}
    (margin : P.RoomMargin) (ab : a<t) (i : Fin P.index.m) (H : Space ≃ₜ Space)
    (near : ∀ j, P.site j∈F.later (P.site i) → ∀ x∈(P.bandedDiagram ab).room j,
      ∃ y∈F.solidBox (P.boxes.data (P.index.returned j)), dist (H.symm x) y≤margin.distance) :
    ∀ j, P.site j∈F.later (P.site i) → MapsTo H.symm ((P.bandedDiagram ab).room j)
      (cthickening (margin.width i) (K.curve '' F.later (P.site i))) := by
  intro j later x hx
  obtain ⟨y,byBox,close⟩ := near j later x hx
  exact margin.inside i j later y byBox _ close

theorem ProtectedCube.RoomMargin.splits_from_labels {F : WallData K a t} {P : F.ProtectedCube}
    (margin : P.RoomMargin) (ab : a<t) (i : Fin P.index.m) (z : Marks)
    {W : Space ≃ₜ Space} {r : ℝ} (ins : MapsTo W (closedArc K z.1.1 z.1.2) (ball 0 r))
    (out : MapsTo W (closedArc K z.2.1 z.2.2 ∪ cthickening (margin.width i) (K.curve '' F.later (P.site i)))
      (closedBall 0 r)ᶜ) (H : Space ≃ₜ Space) (f g : AddCircle (3:ℝ) → Space)
    (ef : Topology.IsEmbedding f) (eg : Topology.IsEmbedding g)
    (link : P.surgery i (fun _ => P.color i)=range f ∪ range g)
    (early : H '' closedArc K z.1.1 z.1.2=range f) (late : H '' closedArc K z.2.1 z.2.2=range g)
    (near : ∀ j, P.site j∈F.later (P.site i) → ∀ x∈(P.bandedDiagram ab).room j,
      ∃ y∈F.solidBox (P.boxes.data (P.index.returned j)), dist (H.symm x) y≤margin.distance) :
    let u := before P.color (P.color i) i
    let v := after P.color (P.color i) i
    SeparatedSmoothing (H.symm.trans W) r (P.surgery i u) ∧
    SeparatedSmoothing (H.symm.trans W) r (P.surgery i v) := by
  let u := before P.color (P.color i) i
  have base := separatedSmoothing_of_source_labels H W ef eg link early late ins (fun _ hx => out (.inl hx))
  have left : SeparatedSmoothing (H.symm.trans W) r (P.surgery i u) := by
    rw [←P.diagram_surgery ab] at base ⊢
    apply (P.bandedDiagram ab).transfer i _ _ base
    intro j _ diff
    have later := P.displaced_site_set i ▸ mem_image_of_mem P.site diff.symm
    exact .inr (fun _ hx => out (.inr (margin.inverse_rooms ab i H near j later hx)))
  exact ⟨left,(P.common_surgery_and_recovery ab i).2.2.1 ▸ left⟩

noncomputable def ProtectedCube.RoomMargin.LocalLabels {F : WallData K a t} {P : F.ProtectedCube}
    (m : P.RoomMargin) (ab : a<t) (i : Fin P.index.m) (z : Marks) : Prop :=
  ∃ (H : Space ≃ₜ Space) (f g : AddCircle (3:ℝ) → Space),
    Topology.IsEmbedding f ∧ Topology.IsEmbedding g ∧
    P.surgery i (fun _ => P.color i)=range f ∪ range g ∧
    H '' closedArc K z.1.1 z.1.2=range f ∧ H '' closedArc K z.2.1 z.2.2=range g ∧
    ∀ j, P.site j∈F.later (P.site i) → ∀ x∈(P.bandedDiagram ab).room j,
      ∃ y∈F.solidBox (P.boxes.data (P.index.returned j)), dist (H.symm x) y≤m.distance

theorem ProtectedCube.RoomMargin.split_at_compatible_marks {F : WallData K a t}
    {P : F.ProtectedCube} (m : P.RoomMargin) (ab : a<t) (i : Fin P.index.m)
    (labels : ∀ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) → m.LocalLabels ab i z) :
    ∃ (W : Space ≃ₜ Space) (r : ℝ), 0<r ∧
      SeparatedSmoothing W r (P.surgery i (before P.color (P.color i) i)) ∧
      SeparatedSmoothing W r (P.surgery i (after P.color (P.color i) i)) := by
  obtain ⟨z,⟨G,cut,W,r,rp,ins,out⟩,lab⟩ := ((m.cuts i).and_eventually labels).exists
  obtain ⟨H,f,g,ef,eg,link,early,late,near⟩ := lab ⟨G,cut⟩
  exact ⟨H.symm.trans W,r,rp,m.splits_from_labels ab i z ins out H f g ef eg link early late near⟩

end
end Trefoil.Nondevelopable.WallData

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Nondevelopable Chunk9
open scoped Topology
noncomputable section

noncomputable def BufferedSourceLabels : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ), ¬IsUnknot (range K.curve) → ¬HasTrefoilHexagon K →
    ∀ sel : Selected K a t i, Facts .nondevelopable K a t i →
    ∃ (F : WallData K a t) (P : F.ProtectedCube) (m : P.RoomMargin), ∀ j,
      ∀ᶠ z : Marks in 𝓝 ((a,P.site j),(P.site j,t)),
        (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) →
          m.LocalLabels sel.loss.in_source_turn.1 j z

theorem classified_cube_with_room_margin {K : AnalyticKnot} {a t i : ℝ}
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (sel : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t) (P : F.ProtectedCube), Nonempty P.RoomMargin := by
  obtain ⟨D,rank,_⟩ := nondevelopable_data facts
  obtain ⟨F,_,_⟩ := D.nondevelopable_wallData sel.anchor sel.loss.in_source_turn.2 rank
  obtain ⟨P,m⟩ := F.cube_with_room_margin knotted free
  exact ⟨F,P,m⟩

theorem canonical_splits_of_buffered_source_labels (source : BufferedSourceLabels) :
    CanonicalSmoothingSplits := by
  intro K a t i knotted free sel facts
  obtain ⟨F,P,m,labels⟩ := source K a t i knotted free sel facts
  refine ⟨F,P,?_⟩
  intro j
  obtain ⟨W,r,rp,left,_⟩ := m.split_at_compatible_marks sel.loss.in_source_turn.1 j (labels j)
  exact ⟨W,r,rp,left⟩

theorem manuscript_of_buffered_source_labels_and_spanning (source : BufferedSourceLabels)
    (spheres : SplitResolutionSpanningSpheres) : Manuscript.ManuscriptClaim :=
  manuscript_of_canonical_splits_and_spanning (canonical_splits_of_buffered_source_labels source) spheres

end
end Trefoil.OneHole.Extraction.ProofBlocks
