import TrexagonCompat
import RegularDevelopableAffine
import TransferProgress

namespace Trefoil
open Set
noncomputable section

noncomputable def linearKnot (K : AnalyticKnot) (L : Space ≃L[ℝ] Space) : AnalyticKnot :=
  affineKnot K L.toLinearEquiv.toAffineEquiv

@[simp] theorem linearKnot_curve (K : AnalyticKnot) (L : Space ≃L[ℝ] Space) (s : ℝ) :
    (linearKnot K L).curve s=L (K.curve s) := rfl

@[simp] theorem linearKnot_deriv (K : AnalyticKnot) (L : Space ≃L[ℝ] Space) (s : ℝ) :
    deriv (linearKnot K L).curve s=L (deriv K.curve s) := by
  exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (K.analytic s trivial).differentiableAt.hasDerivAt).deriv

theorem edge_linear (L : Space ≃L[ℝ] Space) (A B : Space) (u : ℝ) :
    edge (L A) (L B) u=L (edge A B u) := by simp [edge]

theorem closedArc_linear (K : AnalyticKnot) (L : Space ≃L[ℝ] Space) (a b : ℝ) :
    OneHole.closedArc (linearKnot K L) a b=L '' OneHole.closedArc K a b :=
  shortcut_affine_frame K L.toLinearEquiv.toAffineEquiv a b

namespace OneHole.Extraction

noncomputable def GoodCut.linear {K : AnalyticKnot} (G : GoodCut K) (L : Space ≃L[ℝ] Space) :
    GoodCut (linearKnot K L) where
  normal := G.normal.comp L.symm.toContinuousLinearMap
  level := G.level
  transverse := by
    intro t ht
    simpa using! G.transverse t (by simpa using! ht)
  noThree := by
    intro a b c ha hb hc ab ac bc
    have h := G.noThree a b c (by simpa using! ha) (by simpa using! hb) (by simpa using! hc)
      (fun e => ab (congrArg L e)) (fun e => ac (congrArg L e)) (fun e => bc (congrArg L e))
    have mapped := h.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
    convert! mapped using 1
    ext j
    fin_cases j <;> simp [Function.comp_def,linearKnot_curve,map_sub]

theorem simpleClosure_linear_iff (K : AnalyticKnot) (L : Space ≃L[ℝ] Space) (a b : ℝ) :
    simpleClosure (linearKnot K L) a b ↔ simpleClosure K a b := by
  have chord : edge ((linearKnot K L).curve b) ((linearKnot K L).curve a) '' Ioo (0:ℝ) 1=
      L '' (edge (K.curve b) (K.curve a) '' Ioo (0:ℝ) 1) := by
    rw [image_image]
    exact image_congr (fun u _ => edge_linear L _ _ u)
  have source : (linearKnot K L).curve '' Icc a b=L '' (K.curve '' Icc a b) := by
    rw [image_image]
    rfl
  rw [simpleClosure,chord,source,disjoint_image_iff L.injective]
  rfl

theorem PrivateCut.linear {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (L : Space ≃L[ℝ] Space) :
    PrivateCut (linearKnot K L) a l r b (G.linear L) := by
  refine ⟨cut.order,?_,?_,?_,?_,?_,?_⟩
  · simpa [GoodCut.linear] using! cut.hits
  · obtain ⟨v,hv,w,hw,hit⟩ := cut.crosses
    exact ⟨v,hv,w,hw,by simpa only [linearKnot_curve,edge_linear] using! congrArg L hit⟩
  · have mapped := cut.transverse.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
    convert! mapped using 1
    ext j
    fin_cases j <;> simp [Function.comp_def,linearKnot_curve,linearKnot_deriv,map_sub]
  · exact (simpleClosure_linear_iff K L a l).mpr cut.firstSimple
  · exact (simpleClosure_linear_iff K L r b).mpr cut.secondSimple
  · rw [closedArc_linear,closedArc_linear]
    exact (disjoint_image_iff L.injective).mpr cut.disjointLoops

end OneHole.Extraction
end
end Trefoil
