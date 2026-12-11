import TrexagonCompat
import MovingSmoothingSphere
import PhysicalFiberCoordinates
import PhysicalRibbonSphereFamily
import CentralCapGeometry

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

noncomputable def recenteredSphere (G : Space ≃ₜ Space) (L : ℝ → Space ≃L[ℝ] Space)
    (U Q : ℝ → Space) (b c s : ℝ) : Space ≃ₜ Space :=
  ((((G.trans (Homeomorph.subRight (c • L b (U b)))).trans
    (L b).symm.toHomeomorph).trans (L s).toHomeomorph).trans
    (Homeomorph.addRight (L s (Q b-Q s)+c • L s (U s))))

theorem recenteredSphere_apply (G : Space ≃ₜ Space) (L : ℝ → Space ≃L[ℝ] Space)
    (U Q : ℝ → Space) (b c s : ℝ) (y : Space) :
    recenteredSphere G L U Q b c s y=
      L s ((L b).symm (G y-c • L b (U b)))+L s (Q b-Q s)+c • L s (U s) := by
  change L s ((L b).symm (G y-c • L b (U b)))+
    (L s (Q b-Q s)+c • L s (U s))=_
  abel

@[simp] theorem recenteredSphere_base (G : Space ≃ₜ Space) (L : ℝ → Space ≃L[ℝ] Space)
    (U Q : ℝ → Space) (b c : ℝ) : recenteredSphere G L U Q b c b=G := by
  ext y
  rw [recenteredSphere_apply,ContinuousLinearEquiv.apply_symm_apply]
  simp only [sub_self,map_zero,add_zero,sub_add_cancel]

theorem recenteredSphere_continuous (G : Space ≃ₜ Space) (L : ℝ → Space ≃L[ℝ] Space)
    (U Q : ℝ → Space) (b c : ℝ)
    (joint : Continuous (fun p : ℝ × Space => L p.1 p.2))
    (continuousU : Continuous U) (continuousQ : Continuous Q) :
    Continuous (fun p : ℝ × Space => recenteredSphere G L U Q b c p.1 p.2) := by
  simp only [recenteredSphere_apply]
  have one : Continuous (fun p : ℝ × Space =>
      L p.1 ((L b).symm (G p.2-c • L b (U b)))) :=
    joint.comp (continuous_fst.prodMk ((L b).symm.continuous.comp
      ((G.continuous.comp continuous_snd).sub continuous_const)))
  have two : Continuous (fun p : ℝ × Space => L p.1 (Q b-Q p.1)) :=
    joint.comp (continuous_fst.prodMk (continuous_const.sub (continuousQ.comp continuous_fst)))
  have three : Continuous (fun p : ℝ × Space => c • L p.1 (U p.1)) :=
    (continuous_const (y := c)).smul (joint.comp (continuous_fst.prodMk (continuousU.comp continuous_fst)))
  exact (one.add two).add three

theorem recenteredSphere_inverse_continuous (G : Space ≃ₜ Space) (L : ℝ → Space ≃L[ℝ] Space)
    (U Q : ℝ → Space) (b c : ℝ)
    (joint : Continuous (fun p : ℝ × Space => L p.1 p.2))
    (inverse : Continuous (fun p : ℝ × Space => (L p.1).symm p.2))
    (continuousU : Continuous U) (continuousQ : Continuous Q) :
    Continuous (fun p : ℝ × Space => (recenteredSphere G L U Q b c p.1).symm p.2) := by
  change Continuous (fun p : ℝ × Space =>
    G.symm (L b ((L p.1).symm
      (p.2-(L p.1 (Q b-Q p.1)+c • L p.1 (U p.1))))+c • L b (U b)))
  have normal : Continuous (fun p : ℝ × Space => L p.1 (Q b-Q p.1)+c • L p.1 (U p.1)) :=
    (joint.comp (continuous_fst.prodMk (continuous_const.sub (continuousQ.comp continuous_fst)))).add
      ((continuous_const (y := c)).smul (joint.comp (continuous_fst.prodMk (continuousU.comp continuous_fst))))
  exact G.symm.continuous.comp (((L b).continuous.comp
    (inverse.comp (continuous_fst.prodMk (continuous_snd.sub normal)))).add continuous_const)

theorem recenteredSphere_patch (G : Space ≃ₜ Space) (L : ℝ → Space ≃L[ℝ] Space)
    (U Q : ℝ → Space) (b c : ℝ) {δ : ℝ}
    (patch : ∀y∈ball (Q b) δ,G y=L b (y-Q b)+c • L b (U b)) :
    ∀s y,y∈ball (Q b) δ →
      recenteredSphere G L U Q b c s y=L s (y-Q s)+c • L s (U s) := by
  intro s y hy
  rw [recenteredSphere_apply,patch y hy,add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply,←map_add]
  congr 2
  abel

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K}

noncomputable def returnMidpoint (C : MarkedCrossingChart E.toCrossingWindow) (s : ℝ) : Space :=
  C.box s ((1/2:ℝ),crossingStrand (C.height s) ⟨1/2,by constructor <;> norm_num⟩)

theorem returnMidpoint_continuous (C : MarkedCrossingChart E.toCrossingWindow) : Continuous C.returnMidpoint := by
  have strand : Continuous (fun s : ℝ =>
      crossingStrand (C.height s) ⟨1/2,by constructor <;> norm_num⟩) := by
    change Continuous (Complex.equivRealProdCLM.symm ∘
      (fun s : ℝ => ((1-2*(1/2:ℝ))/2,C.height s*(1-(1-2*(1/2:ℝ))^2))))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    fun_prop
  exact C.forward.comp (continuous_id.prodMk (continuous_const.prodMk strand))

@[simp] theorem returnMidpoint_base (C : MarkedCrossingChart E.toCrossingWindow) :
    C.returnMidpoint E.b=C.crossingPoint := by
  have mark := (C.marks.self_of_nhds ⟨1/2,by constructor <;> norm_num⟩).2.2.2
  apply Eq.trans (b:=edge (K.curve E.a) (K.curve E.b) C.w)
  · simpa only [C.atEvent.2.2,div_one,show (1:ℝ)-2*(1/2)=0 by norm_num,
      mul_zero,add_zero] using! mark
  · exact C.crossing.symm

end MarkedCrossingChart
end
end Trefoil.Tangle
