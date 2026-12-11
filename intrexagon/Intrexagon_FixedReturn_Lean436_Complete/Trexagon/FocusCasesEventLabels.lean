import TrexagonCompat
import PhysicalEventApproximation
import MarkedChordEvent

namespace Trefoil.FocusCases
open Set Filter
open scoped Topology

theorem event_active_site_unique {K : AnalyticKnot} (E : OneHole.Event K)
    {i j : ℝ} (hi : i∈E.D.sites) (hj : j∈E.D.sites)
    (ei : E.b∈secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R)
    (ej : E.b∈secantEvents K E.a (E.D.cut j).1 (E.D.cut j).2 E.L E.R) : i=j := by
  obtain ⟨_,v,hv,w,hw,meetI⟩ := ei
  obtain ⟨_,v',hv',w',hw',meetJ⟩ := ej
  obtain ⟨X,unique,_⟩ := E.crossing
  have first : edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) v=X :=
    mem_singleton_iff.mp (unique ▸ (show
      edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) v ∈
      E.D.segments ∩ edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1 from
        ⟨mem_iUnion₂.mpr ⟨i,hi,v,Ioo_subset_Icc_self hv,rfl⟩,
          w,Ioo_subset_Icc_self hw,meetI.symm⟩))
  have second : edge (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2) v'=X :=
    mem_singleton_iff.mp (unique ▸ (show
      edge (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2) v' ∈
      E.D.segments ∩ edge (K.curve E.a) (K.curve E.b) '' Icc (0:ℝ) 1 from
        ⟨mem_iUnion₂.mpr ⟨j,hj,v',Ioo_subset_Icc_self hv',rfl⟩,
          w',Ioo_subset_Icc_self hw',meetJ.symm⟩))
  by_contra different
  exact disjoint_left.mp (E.D.apart hi hj different)
    (first ▸ E.D.localEdge i hi ⟨v,Ioo_subset_Icc_self hv,rfl⟩)
    (second ▸ E.D.localEdge j hj ⟨v',Ioo_subset_Icc_self hv',rfl⟩)

end Trefoil.FocusCases

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter
open scoped Topology

theorem event_crossing_parameters {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) : C.v∈Ioo (0:ℝ) 1 ∧ C.w∈Ioo (0:ℝ) 1 := by
  let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
  have m := C.marks.self_of_nhds mid
  exact ⟨by simpa [mid,C.atEvent.2.1] using! m.1,
    by simpa [mid,C.atEvent.2.2] using! m.2.1⟩

theorem active_site_eq {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) {a t i ε : ℝ}
    (loss : OneHole.Extraction.LocalizedLoss K a t i ε E) : C.i=i := by
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have atEvent : E.b∈Icc E.L E.R :=
    ⟨(E.times.2.1.trans E.times.2.2.1).le,
      (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  exact FocusCases.event_active_site_unique E C.site loss.active.1
    ⟨atEvent,C.v,hv,C.w,hw,C.crossing⟩ loss.active.2

end Trefoil.Tangle.MarkedCrossingChart
