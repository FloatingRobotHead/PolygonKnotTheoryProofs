import TrexagonCompat
import CentralCornerTraces
import CapPairTransport

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def centralRemainder : Set Space :=
  K.curve '' E.D.retainedParams E.b ∪ spectatorEdges E.D C.i

theorem centralRemainder_compact : IsCompact C.centralRemainder := by
  classical
  apply IsCompact.union
  · exact (E.D.compact_params E.b).image ((K.analytic.contDiff (n:=1)).continuous)
  · apply (E.D.sites.erase C.i).finite_toSet.isCompact_biUnion
    intro j _
    exact isCompact_Icc.image (by unfold edge; fun_prop)

theorem editedSource_off_active {s : ℝ} (hs : s∈Icc E.a E.b)
    (outside : s∉Ioo (E.D.cut C.i).1 (E.D.cut C.i).2) :
    E.D.editedSource s∈C.centralRemainder := by
  classical
  by_cases kept : ∀ j∈E.D.sites, s∉Ioo (E.D.cut j).1 (E.D.cut j).2
  · rw [E.D.editedSource_retained kept]
    exact Or.inl ⟨s,⟨hs,kept⟩,rfl⟩
  · push_neg at kept
    obtain ⟨j,hj,inside⟩ := kept
    have ne : j≠C.i := by
      intro eq
      subst j
      exact outside inside
    have den : 0<(E.D.cut j).2-(E.D.cut j).1 :=
      sub_pos.mpr ((E.D.order j hj).2.1.trans (E.D.order j hj).2.2.1)
    refine Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,?_⟩)
    refine ⟨(s-(E.D.cut j).1)/((E.D.cut j).2-(E.D.cut j).1),⟨?_,?_⟩,
      (E.D.editedSource_cut hj (Ioo_subset_Icc_self inside)).symm⟩
    · exact div_nonneg (sub_nonneg.mpr inside.1.le) den.le
    · exact (div_le_one den).mpr (by linarith [inside.2])

theorem early_source_in_remainder :
    E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ⊆ C.centralRemainder := by
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have lb := ((li.trans ir).trans rL).trans (E.times.2.1.trans E.times.2.2.1)
  exact C.editedSource_off_active ⟨hs.1,hs.2.trans lb.le⟩
    (fun inside => (not_lt_of_ge hs.2) inside.1)

theorem late_source_in_remainder :
    E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ⊆ C.centralRemainder := by
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have ar := al.trans (li.trans ir)
  exact C.editedSource_off_active ⟨ar.le.trans hs.1,hs.2⟩
    (fun inside => (not_lt_of_ge hs.1) inside.2)

end MarkedCrossingChart

theorem physical_central_smoothing_to_corner_loops {K : AnalyticKnot}
    (E : OneHole.Event K) (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow, ∃ η∈Ioo (0:ℝ) 1,
      ∀ h : ℝ, 0<h → h≤η → ∃ H : Space ≃ₜ Space,
        (∀ x, x∉E.D.room C.i → H x=x) ∧
        (∀ x∈C.centralRemainder, H x=x) ∧
        H '' C.componentTrace E.b false =
          E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪
          cornerArc C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1) h '' Icc (-1:ℝ) 1 ∧
        H '' C.componentTrace E.b true =
          E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪
          cornerArc C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2) h '' Icc (-1:ℝ) 1 := by
  classical
  obtain ⟨C,affine,free,inRoom⟩ := marked_crossing_chart_central_affine_in_room E F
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
  refine ⟨C,η,⟨ηp,ηu⟩,?_⟩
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
  obtain ⟨H,fixed,left,right⟩ := asymmetric_cap_pair_transport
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
  refine ⟨H,fun x hx => fixed x (Or.inl hx),fun x hx => fixed x (Or.inr hx),?_,?_⟩
  · rw [C.central_early_corner_trace affine,image_union,fixedEarly]
    exact congrArg (fun T => E.D.editedSource '' Icc E.a (E.D.cut C.i).1 ∪ T) left
  · rw [C.central_late_corner_trace affine,image_union,fixedLate]
    exact congrArg (fun T => E.D.editedSource '' Icc (E.D.cut C.i).2 E.b ∪ T) right

end
end Trefoil.Tangle
