import TrexagonCompat
import Trefoil.B07CollarPasting

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section

abbrev WallDirection := sphere (0 : Plane) 2
abbrev WallCircle := WallDirection × Angle
abbrev Passage := Ici (1 : ℝ)
abbrev WidePlane := {z : ℂ // 1≤‖z‖}
abbrev TubeBall := closedBall (0 : Plane) 2
abbrev PuncturedTubeBall := {v : TubeBall // (v.val : Plane)≠0}

theorem bandNorm (w : WallDirection) : ‖w.val‖=2 := mem_sphere_zero_iff_norm.mp w.property
private theorem unitNorm (w : Angle) : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.property

noncomputable def imageChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (ef : IsEmbedding f) {A : Set Y} (h : range f=A) : X ≃ₜ A :=
  ef.toHomeomorph.trans (Homeomorph.setCongr h)

theorem imageChart_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (ef : IsEmbedding f) {A : Set Y} (h : range f=A) (x : X) :
    (imageChart ef h x).val=f x := rfl

theorem wall_iff {P : TubeChart} (ep : IsOpenEmbedding P) (p : Plane × Angle) :
    P p∈tubeWall P ↔ ‖p.1‖=2 := by
  change (_ ∧ ¬_) ↔ _
  rw [closed_iff P ep,interior_iff P ep,not_lt]; exact le_antisymm_iff.symm

noncomputable def wallPoint (P : TubeChart) (s : WallCircle) := P (s.1.val,s.2)

noncomputable def wallChart (P : TubeChart) (ep : IsOpenEmbedding P) : WallCircle ≃ₜ tubeWall P :=
  imageChart (ep.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)) (by
    ext x; constructor
    · rintro ⟨⟨v,w⟩,rfl⟩; exact (wall_iff ep _).mpr (bandNorm v)
    · intro hx
      obtain ⟨⟨v,w⟩,_,eq⟩ := hx.1
      subst x
      exact ⟨(⟨v,mem_sphere_zero_iff_norm.mpr ((wall_iff ep _).mp hx)⟩,w),rfl⟩)

noncomputable def solidChart (P : TubeChart) (ep : IsOpenEmbedding P) : TubeBall × Angle ≃ₜ tubeClosed P :=
  imageChart (ep.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)) (by
    ext x
    constructor
    · rintro ⟨⟨v,w⟩,rfl⟩; exact ⟨_,⟨v.property,mem_univ w⟩,rfl⟩
    · rintro ⟨⟨v,w⟩,⟨hv,_⟩,rfl⟩; exact ⟨(⟨v,hv⟩,w),rfl⟩)

noncomputable def outsidePolar : Angle × Passage ≃ₜ WidePlane where
  toFun p := ⟨p.2.val • p.1.val,by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans p.2.property),unitNorm,mul_one]
    exact p.2.property⟩
  invFun z := (⟨‖z.val‖⁻¹ • z.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (zero_lt_one.trans_le z.property).ne'])⟩,⟨‖z.val‖,z.property⟩)
  left_inv := by
    rintro ⟨w,r⟩
    have hr : 0<r.val := lt_of_lt_of_le zero_lt_one r.property
    have norm : ‖r.val • w.val‖=r.val := by rw [norm_smul,Real.norm_of_nonneg hr.le,unitNorm,mul_one]
    apply Prod.ext
    · apply Subtype.ext; change ‖r.val • w.val‖⁻¹ • (r.val • w.val)=w.val
      rw [norm,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    · exact Subtype.ext norm
  right_inv := by
    intro z; apply Subtype.ext
    change ‖z.val‖ • (‖z.val‖⁻¹ • z.val)=z.val
    rw [smul_smul,mul_inv_cancel₀ (zero_lt_one.trans_le z.property).ne',one_smul]
  continuous_toFun := continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    have cn := (continuous_norm.comp (continuous_subtype_val : Continuous (Subtype.val : WidePlane → ℂ)))
    exact (((cn.inv₀ (fun z => (zero_lt_one.trans_le z.property).ne')).smul
      continuous_subtype_val).subtype_mk _).prodMk (cn.subtype_mk _)

private theorem inward_norm (w : WallDirection) (r : Passage) :
    ‖r.val⁻¹ • w.val‖=2/r.val := by
  have hr : 0<r.val := lt_of_lt_of_le zero_lt_one r.property
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),bandNorm,div_eq_inv_mul]

noncomputable def inwardPolar : WallDirection × Passage ≃ₜ PuncturedTubeBall where
  toFun p := ⟨⟨p.2.val⁻¹ • p.1.val,mem_closedBall_zero_iff.mpr (by
    rw [inward_norm]; exact div_le_self (by norm_num) p.2.property)⟩,by
    apply norm_ne_zero_iff.mp
    rw [inward_norm]; exact (div_pos (by norm_num) (zero_lt_one.trans_le p.2.property)).ne'⟩
  invFun v := (⟨(2/‖v.val.val‖) • v.val.val,mem_sphere_zero_iff_norm.mpr (by
    have pos := norm_pos_iff.mpr v.property
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num) pos.le),div_mul_cancel₀ _ pos.ne'])⟩,
    ⟨2/‖v.val.val‖,(one_le_div (norm_pos_iff.mpr v.property)).mpr
      (mem_closedBall_zero_iff.mp v.val.property)⟩)
  left_inv := by
    rintro ⟨w,r⟩
    have hr : 0<r.val := lt_of_lt_of_le zero_lt_one r.property
    have depth : 2/‖r.val⁻¹ • w.val‖=r.val := by rw [inward_norm]; field_simp <;> ring
    apply Prod.ext
    · apply Subtype.ext; change (2/‖r.val⁻¹ • w.val‖) • (r.val⁻¹ • w.val)=w.val
      rw [depth,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    · exact Subtype.ext depth
  right_inv := by
    intro v; apply Subtype.ext; apply Subtype.ext
    change (2/‖v.val.val‖)⁻¹ • ((2/‖v.val.val‖) • v.val.val)=v.val.val
    rw [smul_smul,inv_mul_cancel₀ (div_ne_zero (by norm_num) (norm_ne_zero_iff.mpr v.property)),one_smul]
  continuous_toFun := by
    have c := continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : WallDirection × Passage → _))
    exact (((c.inv₀ (fun p => (zero_lt_one.trans_le p.2.property).ne')).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have cv : Continuous (fun v : PuncturedTubeBall => v.val.val) := continuous_subtype_val.comp continuous_subtype_val
    have cr : Continuous (fun v : PuncturedTubeBall => 2/‖v.val.val‖) :=
      continuous_const.div cv.norm (fun v => norm_ne_zero_iff.mpr v.property)
    exact ((cr.smul cv).subtype_mk _).prodMk (cr.subtype_mk _)

private noncomputable def switchLast (A B C : Type*) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] :
    (A × B) × C ≃ₜ (A × C) × B where
  toFun := fun p => ((p.1.1,p.2),p.1.2)
  invFun := fun p => ((p.1.1,p.2),p.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def inwardChart (P : TubeChart) (ep : IsOpenEmbedding P) : WallCircle × Passage → tubeClosed P :=
  solidChart P ep ∘ Prod.map (Subtype.val : PuncturedTubeBall → TubeBall) id ∘
    (inwardPolar.prodCongr (Homeomorph.refl Angle)) ∘ switchLast _ _ _

theorem inwardChart_open (P : TubeChart) (ep : IsOpenEmbedding P) : IsOpenEmbedding (inwardChart P ep) := by
  have op : IsOpen {v : TubeBall | (v.val : Plane)≠0} := isOpen_ne_fun continuous_subtype_val continuous_const
  exact (solidChart P ep).isOpenEmbedding.comp ((op.isOpenEmbedding_subtypeVal.prodMap
    IsOpenEmbedding.id).comp ((inwardPolar.prodCongr (Homeomorph.refl Angle)).isOpenEmbedding.comp
      (switchLast WallDirection Angle Passage).isOpenEmbedding))

theorem inwardChart_val (P : TubeChart) (ep : IsOpenEmbedding P) (w : WallCircle) (r : Passage) :
    (inwardChart P ep (w,r)).val=P (r.val⁻¹ • w.1.val,w.2) := rfl

theorem inwardChart_interior (P : TubeChart) (ep : IsOpenEmbedding P) (w : WallCircle) (r : Passage) :
    (inwardChart P ep (w,r)).val∈tubeInterior P ↔ 1<r.val := by
  rw [inwardChart_val,interior_iff P ep]
  change ‖r.val⁻¹ • w.1.val‖<2 ↔ _
  rw [inward_norm,div_lt_iff₀ (zero_lt_one.trans_le r.property)]
  constructor <;> intro h <;> linarith

end
end TrexagonTransfer.BandAnnulus
