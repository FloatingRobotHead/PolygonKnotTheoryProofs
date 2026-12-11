import TrexagonCompat
import Trefoil.PrivateChordOrder
import NondevelopableUniformTrace

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing GraphMetric IntervalPartition
open scoped Topology
open private sourceEdge_range from NondevelopableUniformTrace
open private level_continuous from Trefoil.PrivateCapDisks
open private level_order from Trefoil.PrivateCapObservers
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

theorem union_bool_sets {X : Type*} (f : Bool → Set X) : (⋃ b, f b)=f false ∪ f true := by
  ext x
  constructor
  · intro h
    obtain ⟨b,h⟩ := mem_iUnion.mp h
    cases b with | false => exact Or.inl h | true => exact Or.inr h
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩

noncomputable def rawSource (z : Marks) : Set Space :=
  K.curve '' Icc z.1.1 z.1.2 ∪ K.curve '' Icc z.2.1 z.2.2

noncomputable def rawReturn (z : Marks) : Set Space := ⋃ b : Bool,
  edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 '' Icc 0 1

theorem private_closures (z : Marks) :
    closedArc K z.1.1 z.1.2 ∪ closedArc K z.2.1 z.2.2=rawSource (K:=K) z ∪ rawReturn (K:=K) z := by
  have rev (X Y : Space) : edge X Y '' Icc 0 1=edge Y X '' Icc 0 1 :=
    (segment_eq_image ℝ X Y).symm.trans ((segment_symm ℝ X Y).trans (segment_eq_image ℝ Y X))
  unfold closedArc shortcut rawReturn rawSource
  rw [union_bool_sets,rev (K.curve z.1.2),rev (K.curve z.2.2)]
  simp only [cutEnds,Bool.false_eq_true,if_false,if_true]
  ac_rfl

structure SourceOrder (z : Marks) : Prop where
  low : ∀ j, z.1.1<P.boxes.sourceLeft P.index j
  high : ∀ j, P.boxes.sourceRight P.index j<z.2.2

theorem source_order_near (i : Fin P.index.m) (ab : a<t) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), P.SourceOrder z := by
  have data := P.boxes.source_holes P.index ab
  have low (j) := ((continuous_fst.fst : Continuous (fun z : Marks => z.1.1)).tendsto
    (P.wallMarks i)).eventually_lt_const (data.1 j)
  have high (j) := ((continuous_snd.snd : Continuous (fun z : Marks => z.2.2)).tendsto
    (P.wallMarks i)).eventually_const_lt (data.2.2.1 j)
  filter_upwards [eventually_all.mpr low,eventually_all.mpr high] with z h k
  exact ⟨h,k⟩

theorem ordered_range (f : C(Time,ℝ)) (b : Bool) (order : if b then StrictAnti f else StrictMono f) :
    range f = if b then Icc (f 1) (f 0) else Icc (f 0) (f 1) := by
  cases b
  · exact monotone_source_range f order
  · apply Subset.antisymm
    · rintro _ ⟨s,rfl⟩
      exact ⟨order.antitone s.property.2,order.antitone s.property.1⟩
    · exact (isPreconnected_range f.continuous).ordConnected.out (mem_range_self 1) (mem_range_self 0)

namespace CapData
variable {P} {i : Fin P.index.m} {z : Marks} (C : P.CapData i z)
theorem level_zero (b : Bool) : C.level b 0=endTime b := by
  cases b <;> apply Subtype.ext <;> simp [level,endTime]

theorem level_one (b : Bool) : C.level b 1=C.tip b := by
  cases b <;> apply Subtype.ext <;> simp [level,tip]

theorem sourceLeg_range (b : Bool) :
    range (C.sourceLeg b)= K.curve '' sideInterval b (D[i].model.source 0)
      (if b then z.2.1 else z.1.2) (D[i].model.source 1) := by
  let f : C(Time,ℝ) := D[i].model.source.comp ⟨C.level b,level_continuous C b⟩
  have mono := (P.boxes.exhaustive (P.index.returned i)).1
  have order : if b then StrictAnti f else StrictMono f := by
    cases b
    · exact mono.comp (level_order C false)
    · exact mono.comp_strictAnti (level_order C true)
  change range (K.curve ∘ f)=_
  rw [range_comp,ordered_range f b order]
  cases b <;> simp [f,C.level_zero,C.level_one,endTime,tip,C.left_tip,C.right_tip,sideInterval]
end CapData

theorem source_partition (i : Fin P.index.m) (ab : a<t) (z : Marks)
    {Aplane : GoodCut K} (A : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 Aplane) (C : P.CapData i z) (ord : P.SourceOrder z) :
    rawSource (K:=K) z =
      ((⋃ k : Fin (P.index.n+1), range (P.cutExterior i z (Sum.inl k))) ∪
       (⋃ (j : Fin P.index.m) (_ : j≠i), range (fun v : Time => K.curve (D[j].model.source v)))) ∪
       (⋃ b, range (C.sourceLeg b)) := by
  let E := P.index
  let B := P.boxes
  let h := E.source.symm (E.returned i)
  let l := B.sourceLeft E
  let r := B.sourceRight E
  have lower : l h=D[i].model.source 0 :=
    congrArg (fun g => (B.data g).model.source 0) (E.source.apply_symm_apply _)
  have upper : r h=D[i].model.source 1 :=
    congrArg (fun g => (B.data g).model.source 1) (E.source.apply_symm_apply _)
  have msrc := (B.exhaustive (E.returned i)).1
  have lo0 := msrc C.order.1
  have lr := msrc C.order.2.1
  have hi1 := msrc C.order.2.2
  let c (b : Bool) := if b then z.2.1 else z.1.2
  have mid (b : Bool) : c b∈Ioo (l h) (r h) := by
    rw [lower,upper]
    have l0 := C.left_tip
    have r1 := C.right_tip
    rw [l0] at lo0
    rw [l0,r1] at lr
    rw [r1] at hi1
    cases b
    · exact ⟨lo0,lr.trans hi1⟩
    · exact ⟨lo0.trans lr,hi1⟩
  have data := B.source_holes E ab
  have ad := A.order.1.trans (A.order.2.1.trans A.order.2.2.1)
  have cuts := two_side_images h z.1.1 z.2.2 c (fun _ => l) (fun _ => r) (fun _ => K.curve) ad
    (fun _ => ord.low) (fun _ => data.2.1) (fun _ => ord.high) (fun _ => data.2.2.2) mid
  have first : rawSource (K:=K) z = ⋃ b : Bool, K.curve '' sideInterval b z.1.1 (c b) z.2.2 := by
    rw [union_bool_sets]; simp [rawSource,c,sideInterval,union_comm]
  rw [first,cuts]
  apply congrArg₂ Set.union
  · apply congrArg₂ Set.union
    · apply iUnion_congr
      intro k
      have bounds := gap_bounds l r ad ord.low data.2.1 ord.high data.2.2.2 k
      exact (sourceEdge_range K bounds.2.1).symm
    · ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨k,ne,hit⟩
        let j := E.returned.symm (E.source k)
        have site : E.returned j=E.source k := E.returned.apply_symm_apply _
        have diff : j≠i := by
          intro eq
          apply ne; apply E.source.injective
          rw [E.source.apply_symm_apply,←site,eq]
        refine ⟨j,diff,?_⟩
        change x∈range (fun v : Time => K.curve ((B.data (E.returned j)).model.source v))
        rw [site,show (fun v : Time => K.curve ((B.data (E.source k)).model.source v))=
          K.curve ∘ (B.data (E.source k)).model.source from rfl,range_comp,
          monotone_source_range _ (B.exhaustive (E.source k)).1]
        exact hit
      · rintro ⟨j,ne,⟨v,rfl⟩⟩
        let k := E.source.symm (E.returned j)
        have site : E.source k=E.returned j := E.source.apply_symm_apply _
        have diff : k≠h := fun eq => ne (E.returned.injective
          (site.symm.trans ((congrArg E.source eq).trans (E.source.apply_symm_apply _))))
        refine ⟨k,diff,mem_image_of_mem K.curve ?_⟩
        change D[j].model.source v∈Icc ((B.data (E.source k)).model.source 0) ((B.data (E.source k)).model.source 1)
        rw [site]
        exact ⟨(B.exhaustive _).1.monotone v.property.1,(B.exhaustive _).1.monotone v.property.2⟩
  · apply iUnion_congr
    intro b
    change K.curve '' sideInterval b (l h) (c b) (r h)=_
    rw [C.sourceLeg_range,lower,upper]

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
