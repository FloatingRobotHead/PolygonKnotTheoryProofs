import TrexagonCompat
import DirectBandSphere

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Topology Trefoil Trefoil.Tangle
open scoped RealInnerProductSpace OnePoint
noncomputable section
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

private abbrev E := EuclideanSpace ℝ (Fin 4)
noncomputable def height (s : AmbientThreeSphere) : ℝ := @inner ℝ E _ (s.val:E) (pole.val:E)
noncomputable def equator : Set AmbientThreeSphere := {s | height s=0}
noncomputable def south : Set AmbientThreeSphere := {s | height s<0}
noncomputable def north : Set AmbientThreeSphere := {s | 0<height s}

private theorem north_pole : height pole=1 := by
  rw [height,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp pole.property]; norm_num

private theorem height_chart (v : Space) :
    height (finitePoint pole v) = (‖v‖^2-4)/(‖v‖^2+4) := by
  let A : (ℝ ∙ (pole.val:E))ᗮ ≃ₗᵢ[ℝ] Space :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere pole)).repr
  change @inner ℝ E _ (((stereographic' 3 pole).symm v).val:E) pole.val=_
  rw [stereographic'_symm_apply]
  change @inner ℝ E _ ((‖(A.symm v).val‖^2+4)⁻¹ • (4:ℝ) • (A.symm v).val +
    (‖(A.symm v).val‖^2+4)⁻¹ • (‖(A.symm v).val‖^2-4) • pole.val) pole.val = _
  have orth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (A.symm v).property
  have unit : @inner ℝ E _ pole.val pole.val = 1 := north_pole
  have n : ‖(A.symm v).val‖ = ‖v‖ := A.symm.norm_map v
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,orth,unit,n]
  ring

theorem hemisphere_models :
    south = finitePoint pole '' ball 0 2 ∧ north = (finitePoint pole '' closedBall 0 2)ᶜ ∧
    equator = finitePoint pole '' sphere 0 2 := by
  let j := finitePoint pole
  have split (s : AmbientThreeSphere) : s=pole ∨ ∃ v, j v=s := by
    by_cases h : s=pole
    · exact .inl h
    · apply Or.inr
      change s ∈ range (finitePoint pole)
      rw [finitePoint_range]
      exact h
  have inj := (finitePoint_openEmbedding pole).injective
  have poleOut {D : Set Space} : pole ∉ j '' D := by
    intro h
    exact (finitePoint_range pole ▸ (image_subset_range _ _ h)) rfl
  have positive (v : Space) : 0 < ‖v‖^2+4 := by positivity
  refine ⟨?_,?_,?_⟩ <;> ext s <;> rcases split s with rfl|⟨v,rfl⟩
  · exact iff_of_false (by change ¬height pole<0; rw [north_pole]; norm_num) poleOut
  · rw [inj.mem_set_image]
    change height (finitePoint pole v)<0 ↔ dist v 0<2
    rw [height_chart,dist_zero_right,div_lt_iff₀ (positive v)]
    constructor <;> intro h <;> nlinarith [norm_nonneg v]
  · exact iff_of_true (by change 0<height pole; rw [north_pole]; norm_num) poleOut
  · change 0<height (finitePoint pole v) ↔ ¬ j v∈j '' closedBall 0 2
    rw [inj.mem_set_image,height_chart,lt_div_iff₀ (positive v),mem_closedBall,dist_zero_right]
    constructor <;> intro h <;> push_neg at * <;> nlinarith [norm_nonneg v]
  · exact iff_of_false (by change height pole≠0; rw [north_pole]; norm_num) poleOut
  · rw [inj.mem_set_image]
    change height (finitePoint pole v)=0 ↔ dist v 0=2
    rw [height_chart,div_eq_zero_iff,dist_zero_right]
    constructor
    · rintro (h|h) <;> nlinarith [norm_nonneg v]
    · intro h; left; rw [h]; norm_num

noncomputable def opposite : AmbientThreeSphere ≃ₜ AmbientThreeSphere where
  toFun z := ⟨-z.val,by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using! z.property⟩
  invFun z := ⟨-z.val,by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using! z.property⟩
  left_inv z := Subtype.ext (neg_neg _)
  right_inv z := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk (fun z => by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using! z.property)
  continuous_invFun := continuous_subtype_val.neg.subtype_mk (fun z => by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using! z.property)

@[simp] theorem height_opposite (s : AmbientThreeSphere) : height (opposite s) = -height s :=
  inner_neg_left _ _

noncomputable def Separates (D A B : Set AmbientThreeSphere) : Prop :=
  ∃ U V : Set AmbientThreeSphere, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    U ∪ V=Dᶜ ∧ A⊆U ∧ B⊆V

theorem chart_of_equatorial_separator {D A B : Set AmbientThreeSphere}
    (sep : Separates D A B) (na : A.Nonempty) (nb : B.Nonempty)
    (Q : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (onto : Q '' D = equator) :
    ∃ H : AmbientThreeSphere ≃ₜ AmbientThreeSphere,
      MapsTo H A (finitePoint pole '' ball 0 2) ∧
      MapsTo H B (finitePoint pole '' closedBall 0 2)ᶜ ∧
      H ⁻¹' (finitePoint pole '' sphere 0 2) = D := by
  obtain ⟨U,V,uop,vop,apart,cover,ua,vb⟩ := sep
  have posmem {s : AmbientThreeSphere} : s∈south ∨ s∈north ↔ s∉equator := by
    change height s<0 ∨ 0<height s ↔ height s≠0
    exact ⟨fun h => h.elim LT.lt.ne LT.lt.ne',lt_or_gt_of_ne⟩
  have equ (x) : Q x ∈ equator ↔ x∈D := by rw [←onto,Q.injective.mem_set_image]
  have covered {x} (hx : x∈U ∨ x∈V) := (posmem.mpr (mt (equ x).mp (show x ∈ Dᶜ by rw [←cover]; exact hx)))
  have cs : IsPreconnected south := hemisphere_models.1.symm ▸
    (convex_ball (0:Space) 2).isPreconnected.image _ (finitePoint_openEmbedding pole).continuous.continuousOn
  have cn : IsPreconnected north := by
    have eq : opposite '' south = north := by
      ext x
      rw [←opposite.apply_symm_apply x,opposite.injective.mem_set_image]
      change height (opposite.symm x)<0 ↔ 0<height (opposite (opposite.symm x))
      rw [height_opposite]; exact neg_pos.symm
    exact eq ▸ cs.image _ opposite.continuous.continuousOn
  have noShared (P : Set AmbientThreeSphere) (conn : IsPreconnected P) (off : Disjoint P equator)
      {x y} (hx : x∈U) (hy : y∈V) (ix : Q x∈P) (iy : Q y∈P) : False := by
    have ci := conn.image Q.symm Q.symm.continuous.continuousOn
    have sub : Q.symm '' P ⊆ U ∪ V := by
      rintro _ ⟨p,hp,rfl⟩
      rw [cover]
      exact fun d => (disjoint_left.mp off hp) (by simpa using! (equ (Q.symm p)).mpr d)
    obtain ⟨_,_,hU,hV⟩ := ci U V uop vop sub
      ⟨x,⟨Q x,ix,Q.symm_apply_apply x⟩,hx⟩ ⟨y,⟨Q y,iy,Q.symm_apply_apply y⟩,hy⟩
    exact disjoint_left.mp apart hU hV
  have sd : Disjoint south equator := disjoint_left.mpr fun _ a => (posmem.mp (.inl a))
  have nd : Disjoint north equator := disjoint_left.mpr fun _ a => (posmem.mp (.inr a))
  obtain ⟨x,hx⟩ := na
  obtain ⟨y,hy⟩ := nb
  rw [←hemisphere_models.1,←hemisphere_models.2.1,←hemisphere_models.2.2]
  rcases covered (.inl (ua hx)) with ix|ix
  · have out : MapsTo Q B north := fun z hz => (covered (.inr (vb hz))).resolve_left
        (noShared _ cs sd (ua hx) (vb hz) ix)
    exact ⟨Q,fun z hz => (covered (.inl (ua hz))).resolve_right (fun bad =>
      noShared _ cn nd (ua hz) (vb hy) bad (out hy)),out,Set.ext equ⟩
  · have out : MapsTo Q B south := fun z hz => (covered (.inr (vb hz))).resolve_right
        (noShared _ cn nd (ua hx) (vb hz) ix)
    refine ⟨Q.trans opposite,?_,?_,?_⟩
    · intro z hz
      have n := (covered (.inl (ua hz))).resolve_left (fun bad => noShared _ cs sd (ua hz) (vb hy) bad (out hy))
      change height (opposite (Q z)) < 0
      exact (height_opposite _).symm ▸ neg_lt_zero.mpr n
    · intro z hz
      change 0 < height (opposite (Q z))
      exact (height_opposite _).symm ▸ neg_pos.mpr (out hz)
    · ext z
      change height (opposite (Q z))=0 ↔ z∈D
      rw [height_opposite,neg_eq_zero]
      exact equ z
end
end TrexagonTransfer.PlanarBand.Direct
