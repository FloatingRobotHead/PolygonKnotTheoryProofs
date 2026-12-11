import TrexagonCompat
import PhysicalCornerReturn

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

theorem capTriangle_subset_movingStrip {X A B : Space} {u : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) :
    capTriangle X A B u u⊆movingStrip X A B 0 u := by
  rintro z ⟨m,n,hm,hn,total,rfl⟩
  have sum : m+n≤u := by
    rw [←add_div] at total
    exact (div_le_one hu.1).mp total
  have abs : |n-m|≤m+n := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨(m+n,n-m),⟨⟨⟨add_nonneg hm hn,sum⟩,⟨?_,?_⟩⟩,abs⟩,?_⟩
  · have lower := (abs_le.mp abs).1
    change -(1:ℝ)≤n-m
    linarith [hu.2]
  · have upper := (abs_le.mp abs).2
    change n-m≤(1:ℝ)
    linarith [hu.2]
  · dsimp [cornerArc]
    rw [max_eq_right abs]
    module

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K}

theorem physical_smoothing_to_clear_corner_level
    (C : MarkedCrossingChart E.toCrossingWindow) (geometry : C.SmoothGeometry)
    {u : ℝ} (hu : u∈Ioo (0:ℝ) 1)
    (clear : Disjoint
      (movingStrip C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) 0 u ∪
       movingStrip C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) 0 u)
      (E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
       E.D.editedSource '' Icc (E.D.cut C.i).2 E.b)) :
    ∃ε>0,∃H : Space ≃ₜ Space,
      (∀x∈closedBall C.crossingPoint ε,H x=x) ∧
      H '' C.componentTrace E.b false=
        E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
          cornerArc C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) u '' Icc (-1:ℝ) 1 ∧
      H '' C.componentTrace E.b true=
        E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪
          cornerArc C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) u '' Icc (-1:ℝ) 1 ∧
      H '' (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)=
        edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1 := by
  obtain ⟨η,hη,smallTransport⟩ := C.physical_smoothing_to_corner_loops_preserving_return geometry
  let h := min η u
  have hp : 0<h := lt_min hη.1 hu.1
  obtain ⟨εF,εFp,F,_,_,fixBallF,leftF,rightF,wholeF⟩ :=
    smallTransport h hp (min_le_left ..)
  let S := E.D.editedSource '' Icc E.a (E.D.cut C.i).1
  let T := E.D.editedSource '' Icc (E.D.cut C.i).2 E.b
  let R := S∪T
  have closed : IsClosed R :=
    ((isCompact_Icc.image E.D.editedSource_continuous).union
      (isCompact_Icc.image E.D.editedSource_continuous)).isClosed
  have clearLeft : Disjoint
      (capTriangle C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) u u) R :=
    clear.mono_left ((capTriangle_subset_movingStrip hu).trans subset_union_left)
  have clearRight : Disjoint
      (capTriangle C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) u u) R :=
    clear.mono_left ((capTriangle_subset_movingStrip hu).trans subset_union_right)
  obtain ⟨hv,hw,_,_,_,_⟩ := C.central_fraction_bounds
  have atEvent : E.b∈Ioo E.L E.R :=
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  have event : E.b∈secantEvents K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.L E.R :=
    ⟨Ioo_subset_Icc_self atEvent,C.v,hv,C.w,hw,C.crossing⟩
  have ind := E.D.transverse C.i C.site E.b event
  have small : h≤min u u := by simp only [min_self];exact min_le_right ..
  obtain ⟨εG,εGp,G,fixG,fixBallG,leftG,rightG,wholeG⟩ :=
    asymmetric_cap_pair_transport_preserving_return
      (K.curve E.a) (K.curve E.b) (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      C.crossingPoint (deriv K.curve E.b) hw hv C.crossing rfl ind
      hu hu hu hu hp small small closed clearLeft clearRight
  rw [asymmetricCorner_eq_symmetric _ _ _ hu.1] at leftG rightG
  have inverseFixed (x : Space) (hx : x∈R) : G.symm x=x := by
    apply G.injective
    rw [G.apply_symm_apply,fixG x hx]
  have inverseBall (x : Space) (hx : x∈closedBall C.crossingPoint εG) : G.symm x=x := by
    apply G.injective
    rw [G.apply_symm_apply,fixBallG x hx]
  have undoLeft : G.symm ''
      (cornerArc C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) h '' Icc (-1:ℝ) 1)=
      cornerArc C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) u '' Icc (-1:ℝ) 1 := by
    rw [←leftG,image_image]
    simp
  have undoRight : G.symm ''
      (cornerArc C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) h '' Icc (-1:ℝ) 1)=
      cornerArc C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) u '' Icc (-1:ℝ) 1 := by
    rw [←rightG,image_image]
    simp
  have fixedS : G.symm '' S=S := by
    simpa using! (image_congr (g:=id) (fun x hx => inverseFixed x (Or.inl hx)) : G.symm '' S=id '' S)
  have fixedT : G.symm '' T=T := by
    simpa using! (image_congr (g:=id) (fun x hx => inverseFixed x (Or.inr hx)) : G.symm '' T=id '' T)
  have undoWhole : G.symm '' (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)=
      edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1 := by
    calc
      _ = G.symm '' (G '' (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)) := by rw [wholeG]
      _ = _ := by rw [image_image];simp
  refine ⟨min εF εG,lt_min εFp εGp,F.trans G.symm,?_,?_,?_,?_⟩
  · intro x hx
    change G.symm (F x)=x
    rw [fixBallF x (closedBall_subset_closedBall (min_le_left ..) hx),
      inverseBall x (closedBall_subset_closedBall (min_le_right ..) hx)]
  · change (G.symm ∘ F) '' _=_
    rw [image_comp,leftF,image_union,undoLeft]
    exact congrArg (fun (Z : Set Space) => Z∪_) fixedS
  · change (G.symm ∘ F) '' _=_
    rw [image_comp,rightF,image_union,undoRight]
    exact congrArg (fun (Z : Set Space) => Z∪_) fixedT
  · change (G.symm ∘ F) '' _=_
    rw [image_comp,wholeF,undoWhole]

end MarkedCrossingChart
end
end Trefoil.Tangle
