import TrexagonCompat
import MarkedTanglePresentation
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

abbrev ClosedDisk := closedBall (0 : ℂ) 1
abbrev UnitRim := sphere (0 : ℂ) 1
abbrev UnitSphere := sphere (0 : Space) 1

noncomputable def boundaryPoint (u : UnitRim) : ClosedDisk := ⟨u.val,sphere_subset_closedBall u.property⟩

private noncomputable def cone (h : UnitRim ≃ₜ UnitRim) (x : ℂ) : ℂ :=
  if hx : x = 0 then 0 else
    ‖x‖ • (h ((homeomorphUnitSphereProd ℂ ⟨x,hx⟩).1)).val

@[simp] private theorem cone_zero (h : UnitRim ≃ₜ UnitRim) : cone h 0 = 0 := by simp [cone]

@[simp] private theorem cone_norm (h : UnitRim ≃ₜ UnitRim) (x : ℂ) : ‖cone h x‖ = ‖x‖ := by
  by_cases zero : x = 0
  · simp [zero]
  · rw [cone,dif_neg zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      mem_sphere_zero_iff_norm.mp (h _).property,mul_one]

private theorem cone_ray (h : UnitRim ≃ₜ UnitRim) (u : UnitRim) {r : ℝ} (hr : 0 ≤ r) :
    cone h (r • u.val) = r • (h u).val := by
  rcases eq_or_lt_of_le hr with eq|pos
  · simp [←eq]
  have un : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have norm : ‖r • u.val‖ = r := by simp [norm_smul,un,abs_of_pos pos]
  have nz : r • u.val ≠ 0 := norm_pos_iff.mp (by rw [norm]; exact pos)
  have dir : (homeomorphUnitSphereProd ℂ ⟨r • u.val,nz⟩).1 = u := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_apply_fst_coe,norm,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  rw [cone,dif_neg nz,dir,norm]

private theorem cone_continuous (h : UnitRim ≃ₜ UnitRim) : Continuous (cone h) := by
  have punct : ContinuousOn (cone h) ({0}ᶜ : Set ℂ) := by
    apply continuousOn_iff_continuous_restrict.mpr
    have same : ({0}ᶜ : Set ℂ).domRestrict (cone h) = fun z : ({0}ᶜ : Set ℂ) =>
      ‖z.val‖ • (h ((homeomorphUnitSphereProd ℂ z).1)).val := by
      funext z
      exact dif_neg z.property
    rw [same]
    exact continuous_subtype_val.norm.smul
      (continuous_subtype_val.comp (h.continuous.comp (homeomorphUnitSphereProd ℂ).continuous.fst))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases zero : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε ep
    refine ⟨ε,ep,fun y hy => ?_⟩
    simpa only [cone_zero,dist_zero_right,cone_norm] using! hy
  · exact (punct x zero).continuousAt (isOpen_compl_singleton.mem_nhds zero)

private theorem cone_inverse (h : UnitRim ≃ₜ UnitRim) (x : ℂ) : cone h.symm (cone h x) = x := by
  by_cases zero : x = 0
  · simp [zero]
  let c := homeomorphUnitSphereProd ℂ ⟨x,zero⟩
  have repr : c.2.val • c.1.val = x := congrArg Subtype.val
    ((homeomorphUnitSphereProd ℂ).symm_apply_apply ⟨x,zero⟩)
  calc cone h.symm (cone h x) = cone h.symm (cone h (c.2.val • c.1.val)) := by rw [repr]
       _ = c.2.val • c.1.val := by rw [cone_ray h _ c.2.property.le,cone_ray _ _ c.2.property.le,h.symm_apply_apply]
       _ = x := repr

private noncomputable def coneHomeo (h : UnitRim ≃ₜ UnitRim) : ℂ ≃ₜ ℂ where
  toFun := cone h
  invFun := cone h.symm
  left_inv := cone_inverse h
  right_inv := cone_inverse h.symm
  continuous_toFun := cone_continuous h
  continuous_invFun := cone_continuous h.symm

private noncomputable def extendCircle (h : UnitRim ≃ₜ UnitRim) : ClosedDisk ≃ₜ ClosedDisk where
  toFun u := ⟨cone h u.val,mem_closedBall_zero_iff.mpr ((cone_norm h u.val).symm ▸ mem_closedBall_zero_iff.mp u.property)⟩
  invFun u := ⟨cone h.symm u.val,mem_closedBall_zero_iff.mpr ((cone_norm h.symm u.val).symm ▸ mem_closedBall_zero_iff.mp u.property)⟩
  left_inv u := Subtype.ext (cone_inverse h u)
  right_inv u := Subtype.ext (cone_inverse h.symm u)
  continuous_toFun := ((cone_continuous h).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cone_continuous h.symm).comp continuous_subtype_val).subtype_mk _

private theorem extend_boundary (h : UnitRim ≃ₜ UnitRim) (u : UnitRim) :
    extendCircle h (boundaryPoint u) = boundaryPoint (h u) := by
  apply Subtype.ext
  simpa only [one_smul] using! cone_ray h u (r:=1) zero_le_one

private theorem round_eq (p : Space) : p ∈ UnitSphere ↔ (p 0)^2 + ‖Planar.side p‖^2 = 1 := by
  unfold UnitSphere
  rw [EuclideanSpace.sphere_zero_eq _ (by norm_num : (0:ℝ) ≤ 1)]
  change (∑ i, (p i)^2) = 1^2 ↔ _
  rw [Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply,Planar.side_re,Planar.side_im]
  constructor <;> intro h <;> linarith only [h,show (p 1)^2 = p 1*p 1 by ring,show (p 2)^2 = p 2*p 2 by ring]

private noncomputable def projDisk (p : UnitSphere) : ClosedDisk :=
  ⟨Planar.side p.val,mem_closedBall_zero_iff.mpr (by
    have h := (round_eq _).mp p.property
    nlinarith [sq_nonneg (p.val 0),norm_nonneg (Planar.side p.val)])⟩

private noncomputable def height (p : UnitSphere) := p.val 0

private theorem hemisphere_unique {p q : UnitSphere} (coords : projDisk p = projDisk q)
    (sameSide : (0 ≤ height p ∧ 0 ≤ height q) ∨ (height p ≤ 0 ∧ height q ≤ 0)) : p=q := by
  have sideEq : Planar.side p.val = Planar.side q.val := congrArg Subtype.val coords
  have sqp := (round_eq _).mp p.property
  have sqq := (round_eq _).mp q.property
  rw [sideEq] at sqp
  have sq : (p.val 0)^2 = (q.val 0)^2 := by linarith
  have eq : p.val 0 = q.val 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq
    · exact eq
    · unfold height at sameSide
      rcases sameSide with ⟨a,b⟩|⟨a,b⟩ <;> linarith
  exact Subtype.ext (by rw [←Planar.pack_parts p.val,←Planar.pack_parts q.val,eq,sideEq])

private theorem hemisphere_lifts (u : ClosedDisk) :
    ∃ a b : UnitSphere, projDisk a = u ∧ projDisk b = u ∧ height a ≤ 0 ∧ 0 ≤ height b := by
  have bound := mem_closedBall_zero_iff.mp u.property
  have nn : 0 ≤ 1 - ‖u.val‖^2 := by nlinarith [norm_nonneg u.val]
  let r := Real.sqrt (1-‖u.val‖^2)
  have hr : r^2 = 1-‖u.val‖^2 := Real.sq_sqrt nn
  have plus : Planar.pack r u.val ∈ UnitSphere := (round_eq _).mpr (by simp only [Planar.pack_zero,Planar.side_pack]; linarith)
  have minus : Planar.pack (-r) u.val ∈ UnitSphere := (round_eq _).mpr (by simp only [Planar.pack_zero,Planar.side_pack,neg_sq]; linarith)
  exact ⟨⟨_,minus⟩,⟨_,plus⟩,Subtype.ext (Planar.side_pack ..),Subtype.ext (Planar.side_pack ..),
    neg_nonpos.mpr (Real.sqrt_nonneg _),Real.sqrt_nonneg _⟩

theorem sphere_from_two_disks (f g : ClosedDisk → Space) (ef : IsEmbedding f) (eg : IsEmbedding g)
    (boundary : range (f ∘ boundaryPoint) = range (g ∘ boundaryPoint))
    (common : range f ∩ range g = range (f ∘ boundaryPoint)) :
    ∃ Q : UnitSphere → Space, IsEmbedding Q ∧ range Q = range f ∪ range g := by
  have eb : IsEmbedding boundaryPoint := IsEmbedding.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal
  let F := ((ef.comp eb).toHomeomorph).trans (Homeomorph.setCongr boundary)
  let G := (eg.comp eb).toHomeomorph
  let h := F.trans G.symm
  let E := extendCircle h
  let k := g ∘ E
  have ek := eg.comp E.isEmbedding
  have kr : range k = range g := by rw [show k = g ∘ E from rfl,range_comp,E.surjective.range_eq,image_univ]
  have agree (u) : f (boundaryPoint u) = k (boundaryPoint u) := by
    change f (boundaryPoint u) = g (extendCircle h (boundaryPoint u))
    rw [extend_boundary]
    exact (congrArg Subtype.val (G.apply_symm_apply (F u))).symm
  have cross {a b} (eq : f a = k b) : a=b ∧ a.val ∈ UnitRim := by
    have inG : f a ∈ range g := kr ▸ ⟨b,eq.symm⟩
    obtain ⟨u,hu⟩ := (common ▸ (⟨mem_range_self a,inG⟩ : f a ∈ range f ∩ range g) : f a ∈ range (f ∘ boundaryPoint))
    have ha : boundaryPoint u = a := ef.injective hu
    have hb : boundaryPoint u = b := ek.injective ((agree u).symm.trans (hu.trans eq))
    exact ⟨ha.symm.trans hb,ha ▸ u.property⟩
  let Q (p : UnitSphere) := if height p ≤ 0 then f (projDisk p) else k (projDisk p)
  have cp : Continuous projDisk := (Planar.side.continuous.comp continuous_subtype_val).subtype_mk _
  have ch : Continuous height := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have edge (p) (hp : height p = 0) : (projDisk p).val ∈ UnitRim := by
    rw [mem_sphere_zero_iff_norm]
    have sum := (round_eq _).mp p.property
    change p.val 0 = 0 at hp
    change ‖Planar.side p.val‖ = 1
    nlinarith [norm_nonneg (Planar.side p.val)]
  have reverseEdge (p : UnitSphere) (hp : (projDisk p).val ∈ UnitRim) : height p = 0 := by
    have sum := (round_eq _).mp p.property
    have norm : ‖Planar.side p.val‖ = 1 := mem_sphere_zero_iff_norm.mp hp
    unfold height
    nlinarith
  have cq : Continuous Q := continuous_if_le ch continuous_const
    (ef.continuous.comp cp).continuousOn (ek.continuous.comp cp).continuousOn
    (fun p hp => agree ⟨_,edge p hp⟩)
  have inj : Function.Injective Q := by
    intro p q eq
    by_cases hp : height p ≤ 0 <;> by_cases hq : height q ≤ 0 <;> simp only [Q,hp,hq,if_true,if_false] at eq
    · exact hemisphere_unique (ef.injective eq) (Or.inr ⟨hp,hq⟩)
    · obtain ⟨same,on⟩ := cross eq
      exact hemisphere_unique same (Or.inl ⟨(reverseEdge p on).ge,(not_le.mp hq).le⟩)
    · obtain ⟨same,on⟩ := cross eq.symm
      exact hemisphere_unique same.symm (Or.inl ⟨(not_le.mp hp).le,(reverseEdge q on).ge⟩)
    · exact hemisphere_unique (ek.injective eq) (Or.inl ⟨(not_le.mp hp).le,(not_le.mp hq).le⟩)
  letI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨Q,(cq.isClosedEmbedding inj).isEmbedding,?_⟩
  rw [←kr]
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    by_cases hp : height p ≤ 0 <;> simp only [Q,hp,if_true,if_false] <;>
      first | exact Or.inl (mem_range_self _) | exact Or.inr (mem_range_self _)
  · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
    · obtain ⟨a,_,ha,_,le,_⟩ := hemisphere_lifts u
      exact ⟨a,by simp [Q,le,ha]⟩
    · obtain ⟨_,b,_,hb,_,pos⟩ := hemisphere_lifts u
      refine ⟨b,?_⟩
      by_cases le : height b ≤ 0
      · simp only [Q,le,if_true,hb]
        have on := edge b (le_antisymm le pos)
        rw [hb] at on
        exact agree ⟨_,on⟩
      · simp only [Q,le,if_false,hb]

end
end TrexagonTransfer.MarkedBandBall
