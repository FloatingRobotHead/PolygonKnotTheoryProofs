import TrexagonCompat
import CentralCapGeometry
import TransferProgress

namespace Trefoil.OneHole
open Set Filter
open scoped Topology
noncomputable section
open Extraction

theorem Event.nonplanar {K : AnalyticKnot} (E : Event K) : ¬LiesInPlane K := by
  obtain ⟨i,hi,event⟩ := mem_iUnion₂.mp E.event
  have ind := E.D.transverse i hi E.b event
  rintro ⟨N,nonzero,plane⟩
  let v : Fin 3 → Space := ![deriv K.curve E.b,
    K.curve (E.D.cut i).2-K.curve (E.D.cut i).1,K.curve E.b-K.curve E.a]
  have constant : (fun s => N (K.curve s))=fun _ : ℝ => N (K.curve 0) := funext plane
  have derivative := (N.hasFDerivAt.comp_hasDerivAt E.b
    (K.analytic E.b trivial).differentiableAt.hasDerivAt).deriv
  change deriv (fun s => N (K.curve s)) E.b=N (deriv K.curve E.b) at derivative
  rw [constant,deriv_const] at derivative
  have zero (j : Fin 3) : N (v j)=0 := by
    fin_cases j
    · exact derivative.symm
    · change N (K.curve (E.D.cut i).2-K.curve (E.D.cut i).1)=0
      simp only [map_sub,plane,sub_self]
    · change N (K.curve E.b-K.curve E.a)=0
      simp only [map_sub,plane,sub_self]
  have kernel : Submodule.span ℝ (range v)≤LinearMap.ker N.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact zero j)
  have full : Submodule.span ℝ (range v)=⊤ := ind.span_eq_top_of_card_eq_finrank
    (by simp [finrank_euclideanSpace_fin])
  rw [full] at kernel
  exact nonzero (ContinuousLinearMap.ext (fun x =>
    kernel (Submodule.mem_top : x∈(⊤ : Submodule ℝ Space))))

theorem Event.private_cuts_at_chart {K : AnalyticKnot} (E : Event K)
    (C : Tangle.MarkedCrossingChart E.toCrossingWindow) :
    ∃ᶠ z : Marks in 𝓝 ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)),
      ∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G := by
  obtain ⟨al,li,ir,rl⟩ := E.D.order C.i C.site
  obtain ⟨hv,hw,_⟩ := C.central_fraction_bounds
  have hb : E.b∈Icc E.L E.R :=
    ⟨(E.times.2.1.trans E.times.2.2.1).le,
      (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have ev : E.b∈secantEvents K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.L E.R :=
    ⟨hb,C.v,hv,C.w,hw,C.crossing⟩
  exact private_cuts_accumulate E.nonplanar al (li.trans ir)
    (rl.trans (E.times.2.1.trans E.times.2.2.1))
    (E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2))
    hv hw C.crossing (E.D.transverse C.i C.site E.b ev)

end
end Trefoil.OneHole
