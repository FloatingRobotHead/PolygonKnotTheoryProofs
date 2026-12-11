import TrexagonCompat
import SourceSchoenflies
import BandCoordinateChange

namespace TrexagonTransfer.SourceText.FixedPL
open Set Metric Topology Trefoil Trefoil.Tangle PlanarBand PlanarBand.Direct
open scoped RealInnerProductSpace
open private flat_image from PLBandTheorem
noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 4)
private instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

theorem equator_locally_flat : LocallyFlatSurface equator := by
  intro x hx
  let v : S := -x
  have orth : @Inner.inner ℝ _ _ v.val pole.val = 0 := by
    change @Inner.inner ℝ _ _ (-x.val) pole.val = 0
    rw [inner_neg_left,show @Inner.inner ℝ _ _ x.val pole.val = 0 from hx,neg_zero]
  let V := (ℝ ∙ (v.val : E))ᗮ
  let n : V := ⟨pole.val,by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [real_inner_comm]; exact orth⟩
  let A : V ≃ₗᵢ[ℝ] Space :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere v)).repr
  let e : Space := EuclideanSpace.single 2 1
  let R := (ℝ ∙ (A n - e))ᗮ.reflection
  have send : R (A n) = e := by
    apply Submodule.reflection_sub
    rw [A.norm_map]
    change ‖pole.val‖ = ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖
    simp [mem_sphere_zero_iff_norm.mp pole.property]
  have normal (u : Space) : @Inner.inner ℝ _ _ (A.symm u).val pole.val = R u 2 := by
    calc
      _ = @Inner.inner ℝ _ _ (A.symm u) n := rfl
      _ = @Inner.inner ℝ _ _ u (A n) := by rw [← A.inner_map_map (A.symm u) n,A.apply_symm_apply]
      _ = @Inner.inner ℝ _ _ (R u) e := by rw [←send,R.inner_map_map]
      _ = _ := by simp [e,EuclideanSpace.inner_single_right]
  let j := finitePoint v
  have carrier (u : Space) : j u ∈ equator ↔ R u 2 = 0 := by
    change @Inner.inner ℝ _ _ (((stereographic' 3 v).symm u).val : E) pole.val = 0 ↔ _
    rw [stereographic'_symm_apply]
    change @Inner.inner ℝ _ _ ((‖(A.symm u).val‖^2+4)⁻¹ • (4 : ℝ) • (A.symm u).val +
      (‖(A.symm u).val‖^2+4)⁻¹ • (‖(A.symm u).val‖^2-4) • v.val) pole.val = 0 ↔ _
    simp only [inner_add_left,real_inner_smul_left,orth,normal,mul_zero,add_zero]
    have nonzero : (‖(A.symm u).val‖^2+4) ≠ 0 := by positivity
    simp [nonzero]
  let iso := (finitePoint_openEmbedding v).isEmbedding.toHomeomorph
  refine ⟨range j,(finitePoint_openEmbedding v).isOpen_range,?_,iso.symm.trans R.toHomeomorph,?_⟩
  · rw [finitePoint_range]
    exact ne_neg_of_mem_unit_sphere ℝ x
  · intro u
    have back : j (iso.symm u) = u.val := congrArg Subtype.val (iso.apply_symm_apply u)
    exact back ▸ carrier (iso.symm u)

theorem ambient_split_is_flat {L : Bool → Set S} {D : Set S} (h : AmbientSplitSphere D L) :
    Nonempty (sphere (0 : Space) 1 ≃ₜ D) ∧ LocallyFlatSurface D ∧ Separates D (L false) (L true) := by
  obtain ⟨⟨H,eq⟩,sep⟩ := h
  have undo : H.symm '' equator = D := by rw [←eq,image_image]; simp
  exact ⟨⟨unitSphereEquator.trans ((H.symm.image equator).trans (Homeomorph.setCongr undo))⟩,
    undo ▸ flat_image H.symm (show FlatSurfaceIn equator from equator_locally_flat),sep⟩

noncomputable def FlatSplitSphere (D : Set S) (L : Bool → Set S) : Prop :=
  Nonempty (sphere (0 : Space) 1 ≃ₜ D) ∧ LocallyFlatSurface D ∧ Separates D (L false) (L true)

theorem splitSphere_iff (sc : GeneralisedSchoenflies) (D : Set S) (L : Bool → Set S) :
    AmbientSplitSphere D L ↔ FlatSplitSphere D L := by
  refine ⟨ambient_split_is_flat,?_⟩
  rintro ⟨shape,flat,sep⟩
  obtain ⟨H,eq⟩ := sc D shape flat
  exact ⟨⟨H.symm,by rw [←eq,image_image]; simp⟩,sep⟩

end
end TrexagonTransfer.SourceText.FixedPL
