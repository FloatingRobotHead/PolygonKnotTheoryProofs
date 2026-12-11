import TrexagonCompat
import Trefoil.PrivateClosureCircles
import Trefoil.SelectedSpectatorSlices

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing Tangle
open scoped Topology
open private finite_positive_lower from RegularGeneralFinite
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}

structure Guard (m : P.RoomMargin) where
  radius : ℝ
  pos : 0<radius
  bounded : radius≤m.distance
  room : Fin P.index.m → Set Space
  opened : ∀ j, IsOpen (room j)
  contains : ∀ j, F.solidBox (P.boxes.data (P.index.returned j)) ⊆ room j
  apart : Pairwise (fun j k => Disjoint (room j) (room k))
  isolated : ∀ j k : Fin P.index.m, j≠k → ∀ x∈F.solidBox (P.boxes.data (P.index.returned j)),
    ∀ y∈F.solidBox (P.boxes.data (P.index.returned k)), radius < dist y x

theorem room_guard (m : P.RoomMargin) : Nonempty (Guard m) := by
  obtain ⟨C⟩ := P.boxes.two_face_collars
  have compact (j : Fin P.index.m) : IsCompact (F.solidBox (P.boxes.data (P.index.returned j))) :=
    (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).image (P.boxes.data (P.index.returned j)).model.box.continuous
  choose r rp near using fun j => (compact j).exists_cthickening_subset_open
    (C.open_room (P.index.returned j)) (C.contains (P.index.returned j))
  obtain ⟨δ,dp,lower⟩ := finite_positive_lower r rp
  refine ⟨⟨min δ m.distance,lt_min dp m.positive,min_le_right ..,fun j => C.room (P.index.returned j),
    fun j => C.open_room _,fun j => C.contains _,fun _ _ ne => C.disjoint (fun e => ne (P.index.returned.injective e)),?_⟩⟩
  intro j k ne x hx y hy
  by_contra! close
  have here := near j (mem_cthickening_of_dist_le _ x (r j) _ hx
    (close.trans ((min_le_left ..).trans (lower j).le)))
  exact disjoint_left.mp (C.disjoint (fun eq => ne (P.index.returned.injective eq))) here (C.contains _ hy)

namespace PreparedPrivate
variable {i : Fin P.index.m} {z : Marks} {m : P.RoomMargin} (A : PreparedPrivate i z m)

theorem composite_inverse_bound (guard : Guard m) (τ : Time) (move cap : Space ≃ₜ Space)
    (small : ∀ x, dist (move x) x≤guard.radius)
    (active : ∀ x, x∉guard.room i → cap x=x)
    (j : Fin P.index.m) (later : P.site j∈F.later (P.site i))
    (x : Space) (hx : x∈F.solidBox (P.boxes.data (P.index.returned j))) :
    ∃ y∈F.solidBox (P.boxes.data (P.index.returned j)),
      dist (((A.motion.map τ).trans (move.trans cap)).symm x) y≤m.distance := by
  let T := A.motion.map τ
  have diff : j≠i := by
    rintro rfl
    exact lt_irrefl _ later.2.2
  have notActive : x∉guard.room i := disjoint_left.mp (guard.apart diff) (guard.contains j hx)
  have capFix : cap.symm x=x := cap.injective (by rw [cap.apply_symm_apply,active x notActive])
  let y := move.symm x
  have close : dist y x≤guard.radius := by
    simpa [y,dist_comm] using! small (move.symm x)
  change ∃ w∈_, dist (T.symm (move.symm (cap.symm x))) w≤_
  rw [capFix]
  by_cases inside : y∈F.solidBox (P.boxes.data (P.index.returned j))
  · have keep := (A.motion.solid τ (P.index.returned j) (T.symm y)).mp
      (by simpa [T] using! inside)
    exact ⟨T.symm y,keep,by change dist (T.symm y) (T.symm y)≤m.distance; simpa using! m.positive.le⟩
  · have fixed := A.motion.fixed τ y (by
      intro k _ hit
      have solid : y∈F.solidBox (P.boxes.data k) :=
        (image_mono (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall)) hit
      let l := P.index.returned.symm k
      have hk : P.index.returned l=k := P.index.returned.apply_symm_apply k
      by_cases eq : j=l
      · apply inside
        rw [eq,hk]
        exact solid
      · exact (not_lt_of_ge close) (guard.isolated j l eq x hx y (hk.symm ▸ solid)))
    refine ⟨x,hx,?_⟩
    have same : T.symm y=y := T.injective ((T.apply_symm_apply y).trans fixed.symm)
    change dist (T.symm y) x≤m.distance
    rw [same]
    exact close.trans guard.bounded

noncomputable def FitsSurgery (guard : Guard m) : Prop :=
  ∃ move cap : Space ≃ₜ Space,
    (∀ x, dist (move x) x≤guard.radius) ∧
    (∀ x, x∉guard.room i → cap x=x) ∧
    (move.trans cap) '' (A.motion.map 1 '' (closedArc K z.1.1 z.1.2 ∪ closedArc K z.2.1 z.2.2)) =
      P.surgery i (fun _ => P.color i)

theorem local_labels_of_fit (guard : Guard m) (ab : a<t) (fit : A.FitsSurgery guard) :
    m.LocalLabels ab i z := by
  obtain ⟨G,C,small,active,trace⟩ := fit
  let H := (A.motion.map 1).trans (G.trans C)
  obtain ⟨early,ef,e⟩ := circle_of_simple_closure K A.cut.order.1 (by linarith [A.cut.order.2.1,A.cut.order.2.2.1,A.cut.order.2.2.2]) A.cut.firstSimple
  obtain ⟨late,lf,l⟩ := circle_of_simple_closure K A.cut.order.2.2.1 (by linarith [A.cut.order.1,A.cut.order.2.1,A.cut.order.2.2.2]) A.cut.secondSimple
  have earlyImg : H '' closedArc K z.1.1 z.1.2=range (H ∘ early) := by rw [←e,range_comp]
  have lateImg : H '' closedArc K z.2.1 z.2.2=range (H ∘ late) := by rw [←l,range_comp]
  refine ⟨H,H ∘ early,H ∘ late,H.isEmbedding.comp ef,H.isEmbedding.comp lf,?_,earlyImg,lateImg,?_⟩
  · rw [←earlyImg,←lateImg,←image_union,←trace,←image_comp]
    rfl
  · intro k after x hx
    exact A.composite_inverse_bound guard 1 G C small active k after x ((P.bandedDiagram ab).contained k hx)

end PreparedPrivate

theorem compatible_private_labels_of_fits (m : P.RoomMargin) (ab : a<t) (guard : Guard m)
    (fits : ∀ i : Fin P.index.m, ∃ (z : Marks) (A : PreparedPrivate i z m), A.FitsSurgery guard) :
    P.CompatiblePrivateLabels m ab := by
  intro i
  obtain ⟨z,A,fit⟩ := fits i
  obtain ⟨W,r,rp,ins,out⟩ := A.protection
  obtain ⟨H,f,g,ef,eg,trace,early,late,near⟩ := A.local_labels_of_fit guard ab fit
  exact ⟨z,A.plane,W,r,A.cut,rp,ins,out,H,f,g,ef,eg,trace,early,late,m.inverse_rooms ab i H near⟩

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
