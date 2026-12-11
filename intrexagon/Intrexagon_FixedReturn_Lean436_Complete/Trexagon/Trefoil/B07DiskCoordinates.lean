import TrexagonCompat
import Trefoil.B07PhysicalFrame

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section

abbrev Square := Time × Time
abbrev Plane := ℝ × ℝ
abbrev Disk := closedBall (0 : Plane) 1
abbrev Rim := sphere (0 : Plane) 1

instance : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
instance : CompactSpace Rim := isCompact_iff_compactSpace.mp (isCompact_sphere ..)

theorem paste_embedding {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace P] [CompactSpace X] [T2Space X] [T2Space Y]
    (q : P → X) (cq : Continuous q) (onto : Function.Surjective q)
    (f : P → Y) (cf : Continuous f) (fibers : ∀ a b, q a=q b ↔ f a=f b) :
    ∃ g : X → Y, IsEmbedding g ∧ ∀ a, g (q a)=f a := by
  let g := f ∘ Function.surjInv onto
  have acts (a) : g (q a)=f a := (fibers _ _).mp (Function.surjInv_eq onto _)
  have cg := (cq.isClosedMap.isQuotientMap cq onto).continuous_iff (g:=g)
  have cont : Continuous g := cg.mpr ((funext acts : g ∘ q=f) ▸ cf)
  refine ⟨g,(cont.isClosedEmbedding ?_).isEmbedding,acts⟩
  rintro x y eq
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact (fibers a b).mpr ((acts a).symm.trans (eq.trans (acts b)))

noncomputable def rimIn (z : Rim) : Disk := ⟨z.val,sphere_subset_closedBall z.property⟩

theorem rimIn_embedding : IsEmbedding rimIn := by
  have h : Continuous rimIn := continuous_subtype_val.subtype_mk _
  exact (h.isClosedEmbedding (fun _ _ eq => Subtype.ext (congrArg (fun d : Disk => d.val) eq))).isEmbedding

noncomputable def coordScalar (t : Time) : ℝ := 2*t.val-1

theorem scalar_bound (t : Time) : |coordScalar t|≤1 := by
  unfold coordScalar; exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩

theorem scalar_injective : Function.Injective coordScalar := by
  intro a b h; apply Subtype.ext; unfold coordScalar at h; linarith

noncomputable def squarePoint (p : Square) : Disk :=
  ⟨(coordScalar p.1,coordScalar p.2),mem_closedBall_zero_iff.mpr (max_le (scalar_bound _) (scalar_bound _))⟩

theorem squarePoint_cont : Continuous squarePoint := by unfold squarePoint coordScalar; fun_prop

theorem squarePoint_inj : Function.Injective squarePoint := by
  intro p q h
  exact Prod.ext (scalar_injective (congrArg (fun x : Disk => x.val.1) h)) (scalar_injective (congrArg (fun x : Disk => x.val.2) h))

theorem squarePoint_surj : Function.Surjective squarePoint := by
  rintro ⟨⟨x,y⟩,h⟩
  have h' : max |x| |y| ≤ 1 := mem_closedBall_zero_iff.mp h
  obtain ⟨x0,x1⟩ := abs_le.mp ((le_max_left ..).trans h')
  obtain ⟨y0,y1⟩ := abs_le.mp ((le_max_right ..).trans h')
  refine ⟨(⟨(x+1)/2,by constructor <;> linarith⟩,⟨(y+1)/2,by constructor <;> linarith⟩),Subtype.ext ?_⟩
  apply Prod.ext <;> change 2*((_+1)/2)-1=_ <;> ring

noncomputable def onRay (p : Time × Rim) : Disk := ⟨p.1.val • p.2.val,mem_closedBall_zero_iff.mpr (by
  rw [norm_smul,Real.norm_of_nonneg p.1.property.1,mem_sphere_zero_iff_norm.mp p.2.property,mul_one]
  exact p.1.property.2)⟩

theorem onRay_cont : Continuous onRay := by unfold onRay; fun_prop

theorem onRay_radius (p : Time × Rim) : ‖(onRay p).val‖=p.1.val := by
  change ‖p.1.val • p.2.val‖=_
  rw [norm_smul,Real.norm_of_nonneg p.1.property.1,mem_sphere_zero_iff_norm.mp p.2.property,mul_one]

theorem onRay_fiber (a b : Time × Rim) :
    onRay a=onRay b ↔ a.1=b.1 ∧ (a.1=0 ∨ a.2=b.2) := by
  rcases a with ⟨s,x⟩; rcases b with ⟨t,y⟩
  constructor
  · intro eq
    have st : s=t := Subtype.ext ((onRay_radius _).symm.trans ((congrArg (fun d : Disk => ‖d.val‖) eq).trans (onRay_radius _)))
    subst t
    refine ⟨rfl,?_⟩
    by_cases z : s=0
    · exact .inl z
    · have nz : s.val≠0 := fun h => z (Subtype.ext h)
      have h : s.val • x.val=s.val • y.val := congrArg Subtype.val eq
      exact .inr (Subtype.ext ((smul_right_injective _ nz) h))
  · rintro ⟨rfl,zero|same⟩
    · change s=0 at zero; subst s; apply Subtype.ext; simp [onRay]
    · cases same; rfl

theorem onRay_onto : Function.Surjective onRay := by
  intro x
  by_cases zero : x.val=0
  · let e : Rim := ⟨(1,0),by rw [mem_sphere_zero_iff_norm,Prod.norm_def]; norm_num⟩
    exact ⟨(0,e),Subtype.ext (by change (0:ℝ) • e.val=x.val; rw [zero,zero_smul])⟩
  · have positive := norm_pos_iff.mpr zero
    let u : Rim := ⟨‖x.val‖⁻¹ • x.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr positive.le),inv_mul_cancel₀ positive.ne'])⟩
    refine ⟨(⟨‖x.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp x.property⟩,u),Subtype.ext ?_⟩
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val)=x.val
    rw [smul_smul,mul_inv_cancel₀ positive.ne',one_smul]

theorem extend_rim (h : Rim ≃ₜ Rim) : ∃ H : Disk ≃ₜ Disk, ∀ u, H (rimIn u)=rimIn (h u) := by
  let shift := (Homeomorph.refl Time).prodCongr h
  obtain ⟨g,eg,acts⟩ := paste_embedding onRay onRay_cont onRay_onto (onRay ∘ shift)
    (onRay_cont.comp shift.continuous) (by
      intro a b
      rw [Function.comp_apply,Function.comp_apply,onRay_fiber,onRay_fiber]
      change _ ↔ a.1=b.1 ∧ (a.1=0 ∨ h a.2=h b.2)
      rw [h.injective.eq_iff])
  have onto : Function.Surjective g := by
    intro x; obtain ⟨a,rfl⟩ := onRay_onto x
    exact ⟨onRay (shift.symm a),(acts _).trans (congrArg onRay (shift.apply_symm_apply a))⟩
  let H := (Equiv.ofBijective g ⟨eg.injective,onto⟩).toHomeomorphOfIsInducing eg.isInducing
  refine ⟨H,fun u => ?_⟩
  have one (v : Rim) : onRay (1,v)=rimIn v := Subtype.ext (one_smul _ _)
  change g (rimIn u)=rimIn (h u)
  rw [←one u,acts]
  exact one (h u)

end
end TrexagonTransfer.BandAnnulus
