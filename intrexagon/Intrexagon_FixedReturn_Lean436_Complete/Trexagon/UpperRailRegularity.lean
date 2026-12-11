import TrexagonCompat
import UpperRailSphere
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc

theorem bandUpperCoordinates_eq_on_interval (k : ℝ) {p : ℝ × ℂ}
    (hp : p.1∈Icc (0:ℝ) 1) :
    bandUpperCoordinates k p=
      (p.1,p.2+⟨(1-2*p.1)/2,k*(1-(1-2*p.1)^2)⟩) := by
  simp [bandUpperCoordinates,fullStrand,projIcc_of_mem zero_le_one hp,crossingStrand]

theorem bandUpperCoordinates_smoothAt (k : ℝ) {c : ℝ} (hc : c∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 1 (bandUpperCoordinates k) (c,0) := by
  let P (p : ℝ × ℂ) : ℝ × ℂ :=
    (p.1,p.2+⟨(1-2*p.1)/2,k*(1-(1-2*p.1)^2)⟩)
  have smooth : ContDiff ℝ 1 P := by
    apply ContDiff.prodMk contDiff_fst
    apply ContDiff.add contDiff_snd
    change ContDiff ℝ 1 (Complex.equivRealProdCLM.symm ∘
      (fun p : ℝ × ℂ => ((1-2*p.1)/2,k*(1-(1-2*p.1)^2))))
    apply Complex.equivRealProdCLM.symm.contDiff.comp
    simp only [div_eq_mul_inv]
    fun_prop
  apply smooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hc.1 hc.2)] with p hp
  exact bandUpperCoordinates_eq_on_interval k (Ioo_subset_Icc_self hp)

theorem upper_rail_strict_regular (D : (ℝ × ℂ) ≃ₜ Space)
    (smooth : ContDiff ℝ 1 D) (G : Space ≃ₜ Space) (L : Space ≃L[ℝ] Space)
    {k r c δ : ℝ} (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1) (dp : 0<δ)
    (hit : ‖G (D (bandUpperCoordinates k (c,0)))‖=r)
    (V W : Space)
    (tangent : HasDerivAt (fun z : ℝ => D (bandUpperCoordinates k (z,0))) V c)
    (transverse : ⟪W,L V⟫_ℝ≠0)
    (round : ∀ y∈ball (D (bandUpperCoordinates k (c,0))) δ,
      G y=L (y-D (bandUpperCoordinates k (c,0)))+W) :
    ∃ F : (ℝ × ℂ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p => ‖G (D (bandUpperCoordinates k p))‖) F (c,0) ∧
      F (1,0)≠0 := by
  let Q := D (bandUpperCoordinates k (c,0))
  let f (p : ℝ × ℂ) := L (D (bandUpperCoordinates k p)-Q)+W
  have coord := bandUpperCoordinates_smoothAt k hc
  have localEq : ∀ᶠ p : ℝ × ℂ in 𝓝 (c,0), G (D (bandUpperCoordinates k p))=f p := by
    have near := (D.continuous.continuousAt.comp coord.continuousAt).eventually
      (ball_mem_nhds Q dp)
    exact near.mono (fun p hp => round _ hp)
  have fsmooth : ContDiffAt ℝ 1 f (c,0) :=
    (L.contDiff.contDiffAt.comp (c,0)
      ((smooth.contDiffAt.comp (c,0) coord).sub contDiffAt_const)).add contDiffAt_const
  have fzero : f (c,0)≠0 := by
    have eq := localEq.self_of_nhds
    intro zero
    rw [eq,zero,norm_zero] at hit
    linarith
  have fnorm := fsmooth.norm ℝ fzero
  let F := fderiv ℝ (fun p => ‖f p‖) (c,0)
  have strict : HasStrictFDerivAt (fun p => ‖G (D (bandUpperCoordinates k p))‖) F (c,0) :=
    (fnorm.hasStrictFDerivAt_fderiv (by norm_num)).congr_of_eventuallyEq
      (localEq.mono (fun p eq => congrArg norm eq.symm))
  refine ⟨F,strict,?_⟩
  have slice := (hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℂ))
  have derivNorm := strict.hasFDerivAt.comp_hasDerivAt c slice
  have square := derivNorm.pow 2
  have railAffine := ((L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt c
    (tangent.sub_const Q)).add_const W).norm_sq
  have affineZero : L (D (bandUpperCoordinates k (c,0))-Q)+W=W := by simp [Q]
  change HasDerivAt (fun z => ‖L (D (bandUpperCoordinates k (z,0))-Q)+W‖^2)
    (2*⟪L (D (bandUpperCoordinates k (c,0))-Q)+W,L V⟫_ℝ) c at railAffine
  rw [affineZero] at railAffine
  have eqSlice : ∀ᶠ z : ℝ in 𝓝 c,
      G (D (bandUpperCoordinates k (z,0)))=L (D (bandUpperCoordinates k (z,0))-Q)+W :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually localEq
  have railSquare := railAffine.congr_of_eventuallyEq
    (eqSlice.mono (fun z eq => congrArg (fun x : Space => ‖x‖^2) eq))
  have same := square.unique railSquare
  intro zero
  simp only [zero, mul_zero] at same
  exact transverse (by linarith)

end
end Trefoil.Tangle
