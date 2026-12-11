import TrexagonCompat
import MovingFocusPhysicalTransport
import MarkedFocusExteriorLabels
import Mathlib.Topology.Path

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

structure CollarMarks (s : ℝ) where
  source : Bool → ℝ
  returning : Bool → ℝ
  source_mem : ∀ e, source e ∈ C.sourceTail s e
  return_mem : ∀ e, returning e ∈ C.returnTail s e

noncomputable def CollarMarks.sourceOutside {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool) : Set ℝ :=
  if e then Icc (M.source e) s else Icc E.a (M.source e)

noncomputable def CollarMarks.returnOutside {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool) : Set ℝ :=
  if e then Icc (M.returning e) 1 else Icc 0 (M.returning e)

noncomputable def CollarMarks.localReturn {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool) : Set Space :=
  (E.D.editedSource '' uIcc (M.source e) (C.sourceFoot s e) ∪
    range (C.endCap s (face e))) ∪
    edge (K.curve E.a) (K.curve s) '' uIcc (C.returnFoot s e) (M.returning e)

noncomputable def CollarMarks.exterior {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool) : Set Space :=
  E.D.editedSource '' M.sourceOutside e ∪
    edge (K.curve E.a) (K.curve s) '' M.returnOutside e

theorem CollarMarks.source_split {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool) :
    C.sourceTail s e = uIcc (M.source e) (C.sourceFoot s e) ∪ M.sourceOutside e := by
  have h := M.source_mem e
  cases e
  · change Icc E.a (C.sourceFoot s false) =
      uIcc (M.source false) (C.sourceFoot s false) ∪ Icc E.a (M.source false)
    rw [uIcc_of_le h.2,union_comm,Icc_union_Icc_eq_Icc h.1 h.2]
  · change Icc (C.sourceFoot s true) s =
      uIcc (M.source true) (C.sourceFoot s true) ∪ Icc (M.source true) s
    rw [uIcc_of_ge h.1,Icc_union_Icc_eq_Icc h.1 h.2]

theorem CollarMarks.return_split {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool) :
    C.returnTail s e = uIcc (C.returnFoot s e) (M.returning e) ∪ M.returnOutside e := by
  have h := M.return_mem e
  cases e
  · change Icc 0 (C.returnFoot s false) =
      uIcc (C.returnFoot s false) (M.returning false) ∪ Icc 0 (M.returning false)
    rw [uIcc_of_ge h.2,union_comm,Icc_union_Icc_eq_Icc h.1 h.2]
  · change Icc (C.returnFoot s true) 1 =
      uIcc (C.returnFoot s true) (M.returning true) ∪ Icc (M.returning true) 1
    rw [uIcc_of_le h.1,Icc_union_Icc_eq_Icc h.1 h.2]

theorem CollarMarks.componentTrace_eq {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool) :
    C.componentTrace s e = M.localReturn e ∪ M.exterior e := by
  rw [componentTrace,M.source_split e,M.return_split e]
  simp only [image_union,CollarMarks.localReturn,CollarMarks.exterior]
  ext x
  simp only [mem_union]
  tauto

theorem CollarMarks.spectators_exterior {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ}
    (M : C.CollarMarks s) (hs : s∈Icc E.L E.R)
    (left : (E.D.cut C.i).1 ≤ M.source false)
    (right : M.source true ≤ (E.D.cut C.i).2) :
    spectatorEdges E.D C.i ⊆ M.exterior false ∪ M.exterior true := by
  intro x hx
  obtain ⟨j,hj,jx⟩ := mem_iUnion₂.mp hx
  obtain ⟨ji,jD⟩ := Finset.mem_erase.mp hj
  have onSource : x∈E.D.editedSource '' Icc E.a s := by
    rw [E.D.editedSource_image hs]
    exact Or.inr (mem_iUnion₂.mpr ⟨j,jD,jx⟩)
  obtain ⟨t,ht,eq⟩ := onSource
  have outside : t∉Ioo (E.D.cut C.i).1 (E.D.cut C.i).2 := by
    intro inside
    have active : E.D.editedSource t∈cutEdge K (E.D.cut C.i) := by
      rw [E.D.editedSource_cut C.site (Ioo_subset_Icc_self inside)]
      refine ⟨_,⟨div_nonneg (sub_nonneg.mpr inside.1.le)
        (sub_nonneg.mpr (inside.1.trans inside.2).le),?_⟩,rfl⟩
      exact (div_le_one (sub_pos.mpr (inside.1.trans inside.2))).mpr
        (sub_le_sub_right inside.2.le _)
    exact Set.disjoint_left.mp (E.D.apart C.site jD ji.symm)
      (E.D.localEdge C.i C.site active) (eq.symm ▸ E.D.localEdge j jD jx)
  rcases le_or_gt t (E.D.cut C.i).1 with low|low
  · exact Or.inl (Or.inl ⟨t,⟨ht.1,low.trans left⟩,eq⟩)
  · have high : (E.D.cut C.i).2≤t := le_of_not_gt (fun h => outside ⟨low,h⟩)
    exact Or.inr (Or.inl ⟨t,⟨right.trans high,ht.2⟩,eq⟩)

private noncomputable def intervalPath (a b : ℝ) : Path a b where
  toFun := blend a b
  continuous_toFun := by unfold blend; fun_prop
  source' := by simp [blend]
  target' := by simp [blend]

private theorem intervalPath_range (a b : ℝ) : range (intervalPath a b) = uIcc a b := by
  have between {x y : ℝ} (xy : x≤y) (t : Time) :
      blend x y t∈Icc x y ∧ blend y x t∈Icc x y := by
    dsimp [blend]
    have h := mul_nonneg t.property.1 (sub_nonneg.mpr xy)
    have k := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr xy)
    constructor <;> constructor <;> nlinarith
  have connected : OrdConnected (range (intervalPath a b)) :=
    (isPreconnected_range (intervalPath a b).continuous).ordConnected
  have aa : a∈range (intervalPath a b) := ⟨0,(intervalPath a b).source⟩
  have bb : b∈range (intervalPath a b) := ⟨1,(intervalPath a b).target⟩
  rcases le_total a b with h|h
  · rw [uIcc_of_le h]
    exact Subset.antisymm (by rintro _ ⟨u,rfl⟩; exact (between h u).1)
      (connected.out aa bb)
  · rw [uIcc_of_ge h]
    exact Subset.antisymm (by rintro _ ⟨u,rfl⟩; exact (between h u).2)
      (connected.out bb aa)

theorem endCap_endpoints :
    ∀ᶠ s in 𝓝 E.b, ∀ e : Bool,
      C.endCap s (face e) 0=E.D.editedSource (C.sourceFoot s e) ∧
      C.endCap s (face e) 1=edge (K.curve E.a) (K.curve s) (C.returnFoot s e) := by
  filter_upwards [C.marks] with s marks
  intro e
  have m := marks (face e)
  constructor
  · simpa [endCap,sourceFoot,fixedMark] using!
      m.2.2.1.trans (C.cutTime_point (Ioo_subset_Icc_self m.1)).symm
  · simpa [endCap,returnFoot,movingMark] using! m.2.2.2

private noncomputable def capPath (s : ℝ) (e : Bool)
    (ends : C.endCap s (face e) 0=E.D.editedSource (C.sourceFoot s e) ∧
      C.endCap s (face e) 1=edge (K.curve E.a) (K.curve s) (C.returnFoot s e)) :
    Path (E.D.editedSource (C.sourceFoot s e))
      (edge (K.curve E.a) (K.curve s) (C.returnFoot s e)) where
  toFun := C.endCap s (face e)
  continuous_toFun := by
    exact (C.box s).continuous.comp (by fun_prop)
  source' := ends.1
  target' := ends.2

noncomputable def CollarMarks.localReturnPath {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool)
    (ends : C.endCap s (face e) 0=E.D.editedSource (C.sourceFoot s e) ∧
      C.endCap s (face e) 1=edge (K.curve E.a) (K.curve s) (C.returnFoot s e)) :
    Path (E.D.editedSource (M.source e))
      (edge (K.curve E.a) (K.curve s) (M.returning e)) :=
  (((intervalPath (M.source e) (C.sourceFoot s e)).map E.D.editedSource_continuous).trans
    (C.capPath s e ends)).trans
    ((intervalPath (C.returnFoot s e) (M.returning e)).map (by unfold edge; fun_prop))

theorem CollarMarks.localReturnPath_range {C : MarkedCrossingChart E.toCrossingWindow} {s : ℝ} (M : C.CollarMarks s) (e : Bool)
    (ends : C.endCap s (face e) 0=E.D.editedSource (C.sourceFoot s e) ∧
      C.endCap s (face e) 1=edge (K.curve E.a) (K.curve s) (C.returnFoot s e)) :
    range (M.localReturnPath e ends) = M.localReturn e := by
  simp only [CollarMarks.localReturnPath,Path.trans_range]
  simp only [Path.map_coe,range_comp,intervalPath_range]
  rfl

theorem collared_smoothing_geometry :
    ∀ᶠ s in 𝓝 E.b, ∀ M : C.CollarMarks s,
      ∃ p : ∀ e : Bool, Path (E.D.editedSource (M.source e))
          (edge (K.curve E.a) (K.curve s) (M.returning e)),
        (∀ e, range (p e)=M.localReturn e) ∧
        (∀ e, range (C.smoothingCircle s e)=range (p e) ∪ M.exterior e) ∧
        Disjoint (range (p false)) (range (p true)) ∧
        (∀ e, p e 0=E.D.editedSource (M.source e) ∧
          p e 1=edge (K.curve E.a) (K.curve s) (M.returning e)) := by
  filter_upwards [C.endCap_endpoints,C.smoothingCircles_trace] with s ends trace
  intro M
  let p (e : Bool) := M.localReturnPath e (ends e)
  have ranges (e : Bool) : range (p e)=M.localReturn e :=
    M.localReturnPath_range e (ends e)
  have total (e : Bool) : range (C.smoothingCircle s e)=range (p e) ∪ M.exterior e := by
    rw [(trace.1 e).2,M.componentTrace_eq e,ranges e]
  refine ⟨p,ranges,total,?_,fun e => ⟨(p e).source,(p e).target⟩⟩
  apply trace.2.mono
  · rw [total false]
    exact subset_union_left
  · rw [total true]
    exact subset_union_left

end
end Trefoil.Tangle.MarkedCrossingChart
