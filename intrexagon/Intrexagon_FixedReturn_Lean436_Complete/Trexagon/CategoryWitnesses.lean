import TrexagonCompat
import BandSource
import Trefoil.DiskCylinderChart
import Mathlib.Topology.MetricSpace.Thickening

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Topology Trefoil Trefoil.Tangle
noncomputable section
open private normMap norm_normMap normMap_inv normMap_cont from Trefoil.DiskCylinderChart

theorem planar_disk_of_round {K : Set Space} (H : Space ≃ₜ Space) (round : H '' K = roundCircle) :
    ∃ F : ℂ → Space, IsEmbedding F ∧ F '' sphere 0 1 = K := by
  let L : ℂ → Space := fun z => !₂[z.re,z.im,(0:ℝ)]
  have cL : Continuous L := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i <;> simp [Function.comp_def] <;> fun_prop
  let R : Space → ℂ := fun x => ⟨x 0,x 1⟩
  have cR : Continuous R := Complex.equivRealProdCLM.symm.continuous.comp
    ((EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous)
  have leftInv : Function.LeftInverse R L := fun z => Complex.ext rfl rfl
  have emb : IsEmbedding L := leftInv.isEmbedding cR cL
  have boundary : L '' sphere 0 1 = roundCircle := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have normZ : ‖z‖=1 := by simpa only [mem_sphere,dist_zero_right] using! hz
      refine ⟨z.arg,?_⟩
      ext i; fin_cases i
      · simpa only [normZ,one_mul] using! Complex.norm_mul_cos_arg z
      · simpa only [normZ,one_mul] using! Complex.norm_mul_sin_arg z
      · rfl
    · rintro ⟨t,rfl⟩
      refine ⟨⟨Real.cos t,Real.sin t⟩,?_,rfl⟩
      rw [mem_sphere,dist_zero_right]
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simp [Complex.sq_norm,Complex.normSq_apply,←pow_two,Real.cos_sq_add_sin_sq]
  refine ⟨H.symm ∘ L,H.symm.isEmbedding.comp emb,?_⟩
  rw [image_comp,boundary,←round,image_image]; simp

theorem cube_separation_survives_approximation {A B : Set Space} (ca : IsCompact A) (cb : IsCompact B)
    (sep : SphereSeparated A B) :
    ∃ (T : Space ≃ₜ (Fin 3 → ℝ)) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ V : Space → (Fin 3 → ℝ), (∀ x ∈ A ∪ B, dist (V x) (T x) < δ) →
        MapsTo V A (ball 0 r) ∧ MapsTo V B (closedBall 0 r)ᶜ := by
  obtain ⟨W,r,pos,ins,out⟩ := sep
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let R : Space ≃ₜ (Fin 3 → ℝ) :=
    { toFun := normMap E, invFun := normMap E.symm, left_inv := normMap_inv E,
      right_inv := normMap_inv E.symm, continuous_toFun := normMap_cont E, continuous_invFun := normMap_cont E.symm }
  let T := W.trans R
  have normT (x) : ‖T x‖ = ‖W x‖ := norm_normMap E _
  have a : T '' A ⊆ ball 0 r := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_ball,dist_zero_right,normT] using! ins hx
  have b : T '' B ⊆ (closedBall 0 r)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,normT] using! out hx
  obtain ⟨d,hd,ad⟩ := (ca.image T.continuous).exists_thickening_subset_open isOpen_ball a
  obtain ⟨e,he,be⟩ := (cb.image T.continuous).exists_thickening_subset_open isClosed_closedBall.isOpen_compl b
  refine ⟨T,r,min d e,pos,lt_min hd he,fun V close => ⟨fun x hx => ?_,fun x hx => ?_⟩⟩
  · exact ad (mem_thickening_iff.mpr ⟨T x,mem_image_of_mem _ hx,(close x (.inl hx)).trans_le (min_le_left _ _)⟩)
  · exact be (mem_thickening_iff.mpr ⟨T x,mem_image_of_mem _ hx,(close x (.inr hx)).trans_le (min_le_right _ _)⟩)

end
end TrexagonTransfer.PlanarBand.Direct
