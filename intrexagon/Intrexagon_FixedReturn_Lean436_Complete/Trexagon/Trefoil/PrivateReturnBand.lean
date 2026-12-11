import TrexagonCompat
import MarkedChordSlide
import SplitBandOriginalReturn
import Trefoil.ThinBandSpanningArc
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Trefoil.OneHole.Extraction
open Set Filter Metric SplitBand
open scoped Topology
noncomputable section

theorem PrivateCut.spanning_arc_on_return_band {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHex : ¬HasTrefoilHexagon K) :
    ∃ (F : Space ≃ₜ Space) (ρ c : ℝ), 0<ρ ∧ c∈Ioo (0:ℝ) 1 ∧
      MapsTo F (closedArc K a l) (ball 0 ρ) ∧ MapsTo F (closedArc K r b) (closedBall 0 ρ)ᶜ ∧
      ∀ (R : ℝ × ℝ → Space) (w₀ : ℝ), 0<w₀ → Continuous R →
        ContDiffAt ℝ 1 R (0,c) → (∀ y, R (0,y)=edge (K.curve a) (K.curve b) y) →
        InjOn R (Icc (-w₀) w₀ ×ˢ Icc 0 1) →
        ∃ d∈Ioc (0:ℝ) w₀, ∃ g : ℝ → ℝ, g 0=c ∧ (∀ w∈Icc (-d) d, g w∈Ioo (0:ℝ) 1) ∧
          Topology.IsEmbedding (fun w : Icc (-d) d => R (w.val,g w.val)) ∧
          (F ⁻¹' sphere 0 ρ) ∩ R '' (Icc (-d) d ×ˢ Icc 0 1) =
            range (fun w : Icc (-d) d => R (w.val,g w.val)) := by
  obtain ⟨F,ρ,c,rp,ci,first,last,inter,round⟩ := cut.round_patch_on_original_return noHex
  refine ⟨F,ρ,c,rp,ci,first,last,?_⟩
  intro R w₀ wp cont smooth center embed
  let A := K.curve a
  let B := K.curve b
  let X := edge A B c
  have atX : F X=X-A := round.self_of_nhds
  have nonzero : B-A≠0 := sub_ne_zero.mpr (curve_distinct_short K
    (cut.order.1.trans (cut.order.2.1.trans cut.order.2.2.1)) cut.order.2.2.2)
  have hits (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : F (R (0,y))∈sphere 0 ρ ↔ y=c := by
    rw [center]
    constructor
    · intro h
      have mem := mem_image_of_mem F (mem_image_of_mem (edge A B) hy)
      have both : F (edge A B y)∈sphere 0 ρ ∩ F '' (edge A B '' Icc 0 1) := ⟨h,mem⟩
      rw [inter] at both
      have eq : F (edge A B y)=F X := (mem_singleton_iff.mp both).trans atX.symm
      exact Tangle.chord_parameter_injective (Ne.symm (sub_ne_zero.mp nonzero)) (F.injective eq)
    · rintro rfl
      have h := inter.ge (mem_singleton (X-A))
      exact atX.symm ▸ h.1
  let q (p : ℝ × ℝ) := ‖R p-A‖^2-ρ^2
  have regular : ContDiffAt ℝ 1 q (0,c) := ((smooth.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const
  have der := regular.hasStrictFDerivAt_fderiv (by norm_num)
  let L := fderiv ℝ q (0,c)
  have line : HasDerivAt (fun y : ℝ => ((0:ℝ),y)) (0,1) c :=
    (hasDerivAt_const c (0:ℝ)).prodMk (hasDerivAt_id c)
  have axis (y : ℝ) : q (0,y)=y^2*‖B-A‖^2-ρ^2 := by
    have eq : R (0,y)-A=y • (B-A) := by rw [center]; unfold A B edge; module
    simp [q,eq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have calcDer : HasDerivAt (fun y : ℝ => q (0,y)) (2*c*‖B-A‖^2) c := by
    simp_rw [axis]
    convert! (((hasDerivAt_id c).pow 2).mul_const (‖B-A‖^2)).sub_const (ρ^2) using 1 <;> simp <;> ring
  have value : L (0,1)=2*c*‖B-A‖^2 := (der.hasFDerivAt.comp_hasDerivAt c line).unique calcDer
  have transverse : L (0,1)≠0 := by
    rw [value]
    exact (mul_pos (mul_pos (by norm_num) ci.1) (sq_pos_of_pos (norm_pos_iff.mpr nonzero))).ne'
  have nearR : ∀ᶠ p in 𝓝 ((0:ℝ),c), F (R p)=R p-A := by
    have atR : ∀ᶠ y in 𝓝 (R (0,c)), F y=y-A := by rw [center]; exact round
    exact (cont.continuousAt (x:=(0,c))).eventually atR
  have derivSphere : HasStrictFDerivAt (fun p => ‖F (R p)‖^2-ρ^2) L (0,c) :=
    der.congr_of_eventuallyEq (nearR.mono (fun _ h => congrArg (fun x => ‖x‖^2-ρ^2) h.symm))
  obtain ⟨d,hd,g,gc,inside,arc,sphere⟩ := spanning_arc_on_thin_band (F ∘ R) (F.continuous.comp cont)
    rp wp ci (F.injective.comp_injOn embed) hits derivSphere transverse
  refine ⟨d,hd,g,gc,inside,?_,?_⟩
  · exact F.isEmbedding.of_comp_iff.mp arc
  · ext x
    constructor
    · rintro ⟨on,p,hp,rfl⟩
      obtain ⟨w,eq⟩ := sphere.subset ⟨on,⟨p,hp,rfl⟩⟩
      exact ⟨w,F.injective eq⟩
    · rintro ⟨w,rfl⟩
      have h := sphere.ge (mem_range_self (f:=fun u : Icc (-d) d => F (R (u.val,g u.val))) w)
      exact ⟨h.1,⟨(w.val,g w.val),⟨w.property,Ioo_subset_Icc_self (inside _ w.property)⟩,rfl⟩⟩

end
end Trefoil.OneHole.Extraction
