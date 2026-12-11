import TrexagonCompat
import PhysicalCornerTransport
import CapPairReturn
import SmoothMarkedChordEvent

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

theorem MarkedCrossingChart.physical_smoothing_to_corner_loops_preserving_return {K : AnalyticKnot}
    {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow) (geometry : C.SmoothGeometry) :
    ∃ η∈Ioo (0:ℝ) 1,
      ∀ h : ℝ, 0<h → h≤η → ∃ ε>0, ∃ H : Space ≃ₜ Space,
        (∀ x, x∉E.D.room C.i → H x=x) ∧
        (∀ x∈C.centralRemainder, H x=x) ∧
        (∀ x∈closedBall C.crossingPoint ε,H x=x) ∧
        H '' C.componentTrace E.b false =
          E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
          cornerArc C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) h '' Icc (-1:ℝ) 1 ∧
        H '' C.componentTrace E.b true =
          E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪
          cornerArc C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) h '' Icc (-1:ℝ) 1 ∧
        H '' (edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1)=
          edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1 := by
  classical
  have affine := geometry.centralAffine
  have free := geometry.centralDisjoint
  have inRoom := geometry.centralRoom
  obtain ⟨hv,hw,rv,rw,rv',rw'⟩ := C.central_fraction_bounds
  let α := C.radius/C.w
  let β := C.radius/C.v
  let γ := C.radius/(1-C.w)
  let δ := C.radius/(1-C.v)
  have ha : α∈Ioo (0:ℝ) 1 := ⟨div_pos C.positive hw.1,(div_lt_one hw.1).mpr rw⟩
  have hb : β∈Ioo (0:ℝ) 1 := ⟨div_pos C.positive hv.1,(div_lt_one hv.1).mpr rv⟩
  have hc : γ∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hw.2),(div_lt_one (sub_pos.mpr hw.2)).mpr rw'⟩
  have hd : δ∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hv.2),(div_lt_one (sub_pos.mpr hv.2)).mpr rv'⟩
  let η := min (min α β) (min γ δ)
  have ηp : 0<η := lt_min (lt_min ha.1 hb.1) (lt_min hc.1 hd.1)
  have ηu : η<1 := ((min_le_left (min α β) (min γ δ)).trans (min_le_left α β)).trans_lt ha.2
  refine ⟨η,⟨ηp,ηu⟩,?_⟩
  intro h hp small
  let R := (E.D.room C.i)ᶜ ∪ C.centralRemainder
  have closed : IsClosed R := (E.D.openRoom C.i).isClosed_compl.union C.centralRemainder_compact.isClosed
  have clear : Disjoint (C.box E.b '' cylinder) R := by
    apply disjoint_union_right.mpr
    exact ⟨Set.disjoint_left.mpr (fun x hx out => out (inRoom hx)),free⟩
  obtain ⟨leftTriangle,rightTriangle⟩ := C.central_cap_triangles_in_cylinder affine
  have atEvent : E.b∈Ioo E.L E.R :=
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  have event : E.b∈secantEvents K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.L E.R :=
    ⟨Ioo_subset_Icc_self atEvent,C.v,hv,C.w,hw,C.crossing⟩
  have ind := E.D.transverse C.i C.site E.b event
  obtain ⟨ε,εp,H,fixed,gap,left,right,whole⟩ := asymmetric_cap_pair_transport_preserving_return
    (K.curve E.a) (K.curve E.b) (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
    C.crossingPoint (deriv K.curve E.b) hw hv C.crossing rfl ind ha hb hc hd hp
    (small.trans (min_le_left ..)) (small.trans (min_le_right ..))
    closed (clear.mono_left leftTriangle) (clear.mono_left rightTriangle)
  have fixedEarly : H '' (E.D.editedSource '' Icc E.a (E.D.cut C.i).1)=
      E.D.editedSource '' Icc E.a (E.D.cut C.i).1 := by
    simpa using! (image_congr (g:=id) (fun x hx => fixed x (Or.inr (C.early_source_in_remainder hx))) :
      H '' (E.D.editedSource '' Icc E.a (E.D.cut C.i).1)=id '' (E.D.editedSource '' Icc E.a (E.D.cut C.i).1))
  have fixedLate : H '' (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b)=
      E.D.editedSource '' Icc (E.D.cut C.i).2 E.b := by
    simpa using! (image_congr (g:=id) (fun x hx => fixed x (Or.inr (C.late_source_in_remainder hx))) :
      H '' (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b)=id '' (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b))
  refine ⟨ε,εp,H,fun x hx => fixed x (Or.inl hx),fun x hx => fixed x (Or.inr hx),gap,?_,?_,whole⟩
  · rw [C.central_early_corner_trace affine,image_union,fixedEarly]
    exact congrArg (fun T => E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪ T) left
  · rw [C.central_late_corner_trace affine,image_union,fixedLate]
    exact congrArg (fun T => E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪ T) right

end
end Trefoil.Tangle
