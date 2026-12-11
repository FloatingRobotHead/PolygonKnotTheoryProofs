import TrexagonCompat
import Trefoil.PrivateExteriorClearance

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing Tangle GraphMetric
open scoped Topology
open private spectator_matches actual_face_caps from Trefoil.PrivateSurgeryPhysical
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}
variable {i : Fin P.index.m} {z : Marks} {m : P.RoomMargin} {C : P.CapData i z}
variable {O : P.CapObserver i} {guard : Guard m} {U : guard.Inner i}
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

private theorem raw_pieces (ab : a<t) (A : PreparedPrivate i z m) (C : P.CapData i z)
    (src : P.SourceOrder z) (ord : P.ChordOrder i z)
    (face : ∀ j b v, P.privateFacePoint i j b v z=
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v)) :
    closedArc K z.1.1 z.1.2 ∪ closedArc K z.2.1 z.2.2 =
      ((⋃ k : P.OutsideEdge, range (P.cutExterior i z k)) ∪
        (⋃ (j : Fin P.index.m) (_ : j≠i), (range (fun s : Time => K.curve (D[j].model.source s)) ∪
          range (P.rawInactiveReturn i j z)))) ∪ (⋃ b, C.bent b) := by
  rw [private_closures,P.source_partition i ab z A.cut C src,P.return_partition i z C ord face,
    iUnion_sum (s:=fun k => range (P.cutExterior i z k))]
  simp only [CapData.bent,iUnion_union_distrib]
  ac_rfl

private theorem moved_pieces (i : Fin P.index.m) (z : Marks) :
    (⋃ k, range (P.cutGraph i z k)) =
      ((⋃ k : P.OutsideEdge, range (P.cutExterior i z k)) ∪
        (⋃ (j : Fin P.index.m) (_ : j≠i), range (P.shiftedArc i z (j,false)) ∪ range (P.shiftedArc i z (j,true)))) ∪
        (⋃ b, range (P.shiftedArc i z (i,b))) := by
  rw [iUnion_sum]
  change (_ ∪ ⋃ k : P.InsideEdge, range (P.shiftedArc i z k))=_
  rw [union_assoc]
  apply congrArg (fun X : Set Space => _ ∪ X)
  ext x
  constructor
  · intro hx
    obtain ⟨⟨j,b⟩,h⟩ := mem_iUnion.mp hx
    by_cases eq : j=i
    · subst j; exact Or.inr (mem_iUnion.mpr ⟨b,h⟩)
    · apply Or.inl (mem_iUnion₂.mpr ⟨j,eq,?_⟩)
      cases b with | false => exact Or.inl h | true => exact Or.inr h
  · rintro (h|h)
    · obtain ⟨j,_,h⟩ := mem_iUnion₂.mp h
      rcases h with s|r
      · exact mem_iUnion.mpr ⟨(j,false),s⟩
      · exact mem_iUnion.mpr ⟨(j,true),r⟩
    · obtain ⟨b,h⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨(i,b),h⟩

private theorem image_range_marked {α : Type*} (H : Space ≃ₜ Space) {f g : α → Space}
    (eq : ∀ v, H (f v)=g v) : H '' range f=range g := by
  rw [←range_comp]; exact congrArg range (funext eq)

namespace GuardedComparison
variable {A : PreparedPrivate i z m} (T : GuardedComparison A C O guard U)

private theorem active_fixed (x : Space) (hx : x∈F.solidBox D[i]) : A.motion.map 1 x=x := by
  apply A.motion.fixed
  intro j ne hit
  exact disjoint_left.mp (P.boxes.disjoint ne.symm) hx
    ((image_mono (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall)) hit)

private theorem inactive_fixed (j : Fin P.index.m) (ne : j≠i) (x : Space) (hx : x∈F.solidBox D[j]) :
    T.adjust (A.motion.map 1 x)=A.motion.map 1 x := by
  apply T.off
  intro member
  have near := U.buffer _ _ member (by simpa using! U.positive : dist (A.motion.map 1 x) (A.motion.map 1 x)<U.width)
  exact disjoint_left.mp (guard.apart ne) (guard.contains _ ((A.motion.solid 1 _ _).mpr hx)) near

theorem full_trace (ab : a<t) (src : P.SourceOrder z) (ord : P.ChordOrder i z)
    (win : Icc z.1.1 z.2.2⊆Icc P.L P.U) (down : ∀ b, O.height (cutEnds (K:=K) b z).2<O.height (cutEnds (K:=K) b z).1)
    (face : ∀ j b v, P.privateFacePoint i j b v z=
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v)) :
    T.map '' (closedArc K z.1.1 z.1.2 ∪ closedArc K z.2.1 z.2.2)=P.surgery i (fun _ => P.color i) := by
  let B := (A.motion.map 1).trans T.adjust
  have act (x : Space) : B x=T.adjust (A.motion.map 1 x) := rfl
  have moved : B '' (closedArc K z.1.1 z.1.2 ∪ closedArc K z.2.1 z.2.2)=⋃ k, range (P.cutGraph i z k) := by
    rw [raw_pieces ab A C src ord face,moved_pieces i z]
    simp only [image_union,image_iUnion]
    apply congrArg₂ Set.union
    · apply congrArg₂ Set.union
      · apply iUnion_congr
        intro k
        apply image_range_marked
        intro v
        obtain ⟨h,l⟩ := exterior_fixed T ab src ord win down face k v
        exact (act _).trans ((congrArg T.adjust h).trans l)
      · apply iUnion_congr
        intro j
        apply iUnion_congr
        intro ne
        apply congrArg₂ Set.union
        · apply image_range_marked
          intro v
          have inside : K.curve (D[j].model.source v)∈F.solidBox D[j] :=
            ⟨(v.val,D[j].model.first v),⟨v.property,mem_closedBall_zero_iff.mpr (D[j].model.source_inside v).le⟩,D[j].model.source_eq v⟩
          exact (T.inactive_fixed j ne _ inside).trans ((spectator_matches P i j ne z A.motion face v).1).symm
        · apply image_range_marked
          intro v
          let k := P.index.returned j
          let key : {k : Site (K:=K) (a:=a) (d:=t) // k≠P.index.returned i} :=
            ⟨k,fun h => ne (P.index.returned.injective h)⟩
          have data := A.motion.data key
          have inside : P.rawInactiveReturn i j z v∈F.solidBox D[j] :=
            ⟨(v.val,data.screen v),⟨v.property,mem_closedBall_zero_iff.mpr (data.inside v).le⟩,data.marks v⟩
          exact (T.inactive_fixed j ne _ inside).trans ((spectator_matches P i j ne z A.motion face v).2).symm
    · apply iUnion_congr
      intro b
      have raw : A.motion.map 1 '' C.bent b=C.bent b := by
        calc _ = id '' C.bent b := image_congr (fun x hx => active_fixed x
               (C.cell_solid b (C.bent_in_cell A b hx)))
             _ = _ := image_id _
      change (T.adjust ∘ A.motion.map 1) '' C.bent b=range (P.shiftedArc i z (i,b))
      rw [image_comp,raw,T.straight]
      have geo := C.fiber_geometry A.plane A.cut b (C.level b 0) (C.level_mem b 0)
      have curve (v : Time) : P.shiftedArc i z (i,b) v=edge (C.sourceLeg b 0) (C.returnLeg b 0) v := by
        rw [actual_face_caps P i z C A.plane A.cut face b v,geo.1,geo.2.1]
        rfl
      unfold CapData.flat
      rw [segment_eq_image]
      ext x
      constructor
      · rintro ⟨v,h,rfl⟩
        exact ⟨⟨v,h⟩,curve ⟨v,h⟩⟩
      · rintro ⟨v,rfl⟩
        exact ⟨v.val,v.property,(curve v).symm⟩
  have final : T.map=B.trans T.capped.map.symm := rfl
  rw [final,show ⇑(B.trans T.capped.map.symm)=T.capped.map.symm ∘ B from rfl,image_comp,moved,←T.capped.surgery,
    ←image_comp]
  simp

end GuardedComparison
end
end Trefoil.Nondevelopable.WallData.ProtectedCube
