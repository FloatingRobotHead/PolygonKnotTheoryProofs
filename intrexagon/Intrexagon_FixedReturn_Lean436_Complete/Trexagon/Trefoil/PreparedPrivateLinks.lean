import TrexagonCompat
import Trefoil.StablePrivateProtection
import Trefoil.RoundCubeSpectators

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing Tangle
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}

private theorem chord_reverse (A B : Space) :
    edge A B '' Icc (0:ℝ) 1=edge B A '' Icc (0:ℝ) 1 := by
  exact (segment_eq_image ℝ A B).symm.trans ((segment_symm ℝ A B).trans (segment_eq_image ℝ B A))

structure PreparedPrivate (i : Fin P.index.m) (z : Marks) (m : P.RoomMargin) where
  plane : GoodCut K
  cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 plane
  motion : P.boxes.PrivateMotion (P.index.returned i) z
  protection : SphereSeparated (closedArc K z.1.1 z.1.2)
    (closedArc K z.2.1 z.2.2 ∪ cthickening (m.width i) (K.curve '' F.later (P.site i)))
  inWindow : Icc z.2.1 z.2.2 ⊆ Icc P.L P.U
  lateSource : ∀ j : Fin P.index.m, P.site j ∈ F.later (P.site i) → ∀ v : Time,
    (P.boxes.data (P.index.returned j)).model.source v∈Icc z.2.1 z.2.2

theorem prepared_private_links_on {F : WallData K a t} {P : F.ProtectedCube}
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) (m : P.RoomMargin)
    (stable : ∀ i, ∀ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), ∀ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G →
      SphereSeparated (closedArc K z.1.1 z.1.2)
        (closedArc K z.2.1 z.2.2 ∪ cthickening (m.width i) (K.curve '' F.later (P.site i)))) :
    ∀ i : Fin P.index.m, ∃ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), Nonempty (PreparedPrivate i z m) := by
  intro i
  have later : ∀ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), ∀ j : Fin P.index.m,
      P.site j∈F.later (P.site i) → ∀ v : Time,
        (P.boxes.data (P.index.returned j)).model.source v∈Icc z.2.1 z.2.2 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : P.site j∈F.later (P.site i)
    · let D := P.boxes.data (P.index.returned j)
      have src := F.source_order (P.index.returned i).property (P.index.returned j).property hj.2.1.symm hj.2.2 free
      have lo : P.site i<D.model.source 0 :=
        (P.boxes.exhaustive (P.index.returned i)).2.2.1.trans (P.boxes.source_intervals_ordered src)
      have hi := (P.boxes.source_interval_bounds (P.index.returned j)).2.2
      have low := ((continuous_snd.fst : Continuous (fun z : Marks => z.2.1)).tendsto ((a,P.site i),(P.site i,t))).eventually_lt_const lo
      have high := ((continuous_snd.snd : Continuous (fun z : Marks => z.2.2)).tendsto ((a,P.site i),(P.site i,t))).eventually_const_lt hi
      filter_upwards [low,high] with z left right
      intro _ v
      have mono := (P.boxes.exhaustive (P.index.returned j)).1.monotone
      exact ⟨left.le.trans (mono (show (0 : Time)≤v from v.property.1)),(mono (show v≤(1 : Time) from v.property.2)).trans right.le⟩
    · exact Eventually.of_forall (fun _ h => (hj h).elim)
  have lo : P.L<P.site i := P.lower.trans_lt (P.index.returned i).property.1.1
  have win₁ := ((continuous_snd.fst : Continuous (fun z : Marks => z.2.1)).tendsto ((a,P.site i),(P.site i,t))).eventually_const_lt lo
  have win₂ := ((continuous_snd.snd : Continuous (fun z : Marks => z.2.2)).tendsto ((a,P.site i),(P.site i,t))).eventually_lt_const P.upper
  have many := P.boxes.good_cuts_with_spectator_sections (P.index.returned i) (nonplanar_of_knotted K kn)
  apply (many.and_eventually ((stable i).and (later.and (win₁.and win₂)))).mono
  rintro z ⟨⟨⟨G,cut⟩,sections⟩,safe,src,lo,hi⟩
  obtain ⟨motion⟩ := P.boxes.private_motion_of_sections _ z sections
  exact ⟨⟨G,cut,motion,safe G cut,fun _ h => ⟨lo.le.trans h.1,h.2.trans hi.le⟩,src⟩⟩

theorem prepared_private_links (F : WallData K a t)
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ (P : F.ProtectedCube) (m : P.RoomMargin), ∀ i : Fin P.index.m,
      ∃ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), Nonempty (PreparedPrivate i z m) := by
  obtain ⟨P,m,_,stable⟩ := F.cube_with_stable_protection kn free
  exact ⟨P,m,prepared_private_links_on kn free m stable⟩

namespace PreparedPrivate
variable {i : Fin P.index.m} {z : Marks} {m : P.RoomMargin} (A : PreparedPrivate i z m)

theorem inverse_room (ab : a<t) (τ : Time) (j : Fin P.index.m) (later : P.site j∈F.later (P.site i)) :
    MapsTo (A.motion.map τ).symm ((P.bandedDiagram ab).solid j)
      (cthickening (m.width i) (K.curve '' F.later (P.site i))) := by
  intro x box
  have own := (A.motion.solid τ (P.index.returned j) ((A.motion.map τ).symm x)).mp
    (by simpa using! box)
  exact m.inside i j later _ own _ (by simpa using! m.positive.le)

theorem labelled_split (ab : a<t) (τ : Time) :
    SphereSeparated (A.motion.map τ '' closedArc K z.1.1 z.1.2)
      (A.motion.map τ '' closedArc K z.2.1 z.2.2 ∪
        ⋃ (j : Fin P.index.m) (_ : P.site j∈F.later (P.site i)), (P.bandedDiagram ab).solid j) := by
  obtain ⟨W,r,rp,inside,out⟩ := A.protection
  refine ⟨(A.motion.map τ).symm.trans W,r,rp,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa using! inside hx
  · rintro x (⟨y,hy,rfl⟩|rooms)
    · simpa using! out (.inl hy)
    · obtain ⟨j,late,box⟩ := mem_iUnion₂.mp rooms
      exact out (.inr (A.inverse_room ab τ j late box))

theorem late_trace (j : Fin P.index.m) (later : P.site j∈F.later (P.site i)) :
    let k := P.index.returned j
    let ne : k≠P.index.returned i := fun eq => later.2.2.ne (congrArg (fun w => F.x w.val) eq).symm
    let D := P.boxes.data k
    let q := (A.motion.data ⟨k,ne⟩).screen
    (A.motion.map 1 '' closedArc K z.2.1 z.2.2) ∩ F.solidBox D =
      range (strand D.model.box 0 1 (elbow (D.model.first 0) 0 (D.model.first 1))) ∪
      range (strand D.model.box 0 1 (elbow (q 0) (turnMark (P.color i)) (q 1))) := by
  let k := P.index.returned j
  let ne : k≠P.index.returned i := fun eq => later.2.2.ne (congrArg (fun w => F.x w.val) eq).symm
  let D := P.boxes.data k
  have e : spectatorEnds (F:=F) (P.index.returned i) k z=(K.curve z.2.1,K.curve z.2.2) :=
    if_neg (not_lt.mpr later.2.2.le)
  have src : (K.curve '' Icc z.2.1 z.2.2) ∩ F.solidBox D=range (fun v : Time => K.curve (D.model.source v)) := by
    ext x
    constructor
    · rintro ⟨⟨s,hs,rfl⟩,box⟩
      obtain ⟨v,hv⟩ := P.boxes.source_witness P.short k (A.inWindow hs) box
      exact ⟨v,congrArg K.curve hv⟩
    · rintro ⟨v,rfl⟩
      exact ⟨mem_image_of_mem _ (A.lateSource j later v),
        P.boxes.source_interval_in_solid k ((P.boxes.exhaustive k).2.2.2.2.1 ▸ mem_range_self v)⟩
  have ret := A.motion.chord_trace ⟨k,ne⟩
  dsimp only at ret
  simp only [congrArg Prod.fst e,congrArg Prod.snd e] at ret
  change (A.motion.map 1 '' (K.curve '' Icc z.2.1 z.2.2 ∪
    edge (K.curve z.2.2) (K.curve z.2.1) '' Icc (0:ℝ) 1)) ∩ F.solidBox D=_
  rw [chord_reverse,image_union,union_inter_distrib_right,ret,A.motion.image_inter_solid,src,←range_comp]
  congr 1
  exact congrArg range (funext (A.motion.source ⟨k,ne⟩))

end PreparedPrivate
end
end Trefoil.Nondevelopable.WallData.ProtectedCube
