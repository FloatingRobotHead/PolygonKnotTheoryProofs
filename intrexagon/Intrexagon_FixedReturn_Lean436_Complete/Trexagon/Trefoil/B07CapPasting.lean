import TrexagonCompat
import Trefoil.B07DiskBandAnnulus

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section

abbrev RoundDisk := closedBall (0:ℂ) 1
instance : CompactSpace RoundDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)

noncomputable def boundaryPoint (w : Angle) : RoundDisk := ⟨w.val,sphere_subset_closedBall w.property⟩

private theorem unit_norm (w : Angle) : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.property

noncomputable def diskRay (p : Time × Angle) : RoundDisk := ⟨p.1.val • p.2.val,mem_closedBall_zero_iff.mpr (by
  rw [norm_smul,Real.norm_of_nonneg p.1.property.1,unit_norm,mul_one]; exact p.1.property.2)⟩

theorem diskRay_cont : Continuous diskRay := by unfold diskRay; fun_prop

theorem diskRay_norm (p : Time × Angle) : ‖(diskRay p).val‖=p.1.val := by
  change ‖p.1.val • p.2.val‖=_
  rw [norm_smul,Real.norm_of_nonneg p.1.property.1,unit_norm,mul_one]

theorem diskRay_one (w : Angle) : diskRay (1,w)=boundaryPoint w := Subtype.ext (one_smul _ _)

theorem diskRay_onto : Function.Surjective diskRay := by
  intro x
  by_cases z : x.val=0
  · let one : Angle := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
    exact ⟨(0,one),Subtype.ext (by change (0:ℝ) • one.val=x.val; rw [z,zero_smul])⟩
  · have pos := norm_pos_iff.mpr z
    let w : Angle := ⟨‖x.val‖⁻¹ • x.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne'])⟩
    refine ⟨(⟨‖x.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp x.property⟩,w),Subtype.ext ?_⟩
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val)=x.val
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

theorem diskRay_fiber (a b : Cylinder) : diskRay a=diskRay b ↔ a.1=b.1 ∧ (a.1=0 ∨ a.2=b.2) := by
  rcases a with ⟨s,x⟩; rcases b with ⟨t,y⟩
  constructor
  · intro eq
    have st : s=t := Subtype.ext ((diskRay_norm _).symm.trans ((congrArg (fun d : RoundDisk => ‖d.val‖) eq).trans (diskRay_norm _)))
    subst t
    by_cases z : s=0
    · exact ⟨rfl,.inl z⟩
    · exact ⟨rfl,.inr (Subtype.ext (smul_right_injective ℂ (fun h => z (Subtype.ext h))
        (show s.val • x.val=s.val • y.val from congrArg Subtype.val eq)))⟩
  · rintro ⟨rfl,z|e⟩
    · change s=0 at z; subst s; apply Subtype.ext; simp [diskRay]
    · cases e; rfl

private theorem descend {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace P] [T2Space X] (q : P → X) (cq : Continuous q) (onto : Function.Surjective q)
    (f : P → Y) (cf : Continuous f) (fib : ∀ a b, q a=q b → f a=f b) :
    ∃ g : X → Y, Continuous g ∧ ∀ a, g (q a)=f a := by
  let g := f ∘ Function.surjInv onto
  have acts (a) : g (q a)=f a := fib _ _ (Function.surjInv_eq onto _)
  exact ⟨g,(cq.isClosedMap.isQuotientMap cq onto).continuous_iff.mpr ((funext acts : g ∘ q=f) ▸ cf),acts⟩

theorem fill_from_cone {Y : Type*} [TopologicalSpace Y] (f : Cylinder → Y) (cf : Continuous f)
    (center : ∀ w v, f (0,w)=f (0,v)) :
    ∃ g : RoundDisk → Y, Continuous g ∧ ∀ p, g (diskRay p)=f p := by
  apply descend diskRay diskRay_cont diskRay_onto f cf
  rintro ⟨s,w⟩ ⟨t,v⟩ eq
  obtain ⟨st,z|h⟩ := (diskRay_fiber _ _).mp eq
  · change s=t at st; change s=0 at z; subst t; subst s; exact center w v
  · change s=t at st; change w=v at h; subst t; subst v; rfl

private noncomputable def inner (z : RoundDisk) : RoundDisk := ⟨(1/2:ℝ) • z.val,mem_closedBall_zero_iff.mpr (by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  nlinarith [mem_closedBall_zero_iff.mp z.property])⟩

private noncomputable def outerTime (t : Time) : Time := ⟨1-t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private noncomputable def outer (p : Cylinder) : RoundDisk := diskRay (outerTime p.1,p.2)

private theorem inner_inj : Function.Injective inner := by
  intro x y eq
  exact Subtype.ext (smul_right_injective ℂ (by norm_num : (1/2:ℝ)≠0) (congrArg (fun d : RoundDisk => d.val) eq))

private theorem outer_inj : Function.Injective outer := by
  rintro ⟨t,w⟩ ⟨s,v⟩ eq
  obtain ⟨same,zero|wv⟩ := (diskRay_fiber _ _).mp eq
  · have h : 1-t.val/2=0 := congrArg Subtype.val zero; linarith [t.property.2]
  · have h : 1-t.val/2=1-s.val/2 := congrArg Subtype.val same
    exact Prod.ext (Subtype.ext (by linarith)) wv

private theorem cross (z : RoundDisk) (p : Cylinder) : inner z=outer p ↔ p.1=1 ∧ z=boundaryPoint p.2 := by
  constructor
  · intro eq
    have h := congrArg (fun y : RoundDisk => ‖y.val‖) eq
    change ‖(1/2:ℝ) • z.val‖=‖(diskRay _).val‖ at h
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),diskRay_norm] at h
    change (1/2:ℝ)*‖z.val‖=1-p.1.val/2 at h
    have one : p.1=1 := Subtype.ext (by change p.1.val=1; linarith [p.1.property.2,mem_closedBall_zero_iff.mp z.property])
    refine ⟨one,Subtype.ext (smul_right_injective ℂ (by norm_num : (1/2:ℝ)≠0) ?_)⟩
    have h' : (1/2:ℝ) • z.val=(1-p.1.val/2) • p.2.val := congrArg Subtype.val eq
    rw [one] at h'
    change (1/2:ℝ) • z.val=(1-(1:ℝ)/2) • p.2.val at h'
    simpa only [show (1-(1:ℝ)/2)=1/2 by norm_num] using! h'
  · rintro ⟨one,eq⟩
    apply Subtype.ext
    change (1/2:ℝ) • z.val=(1-p.1.val/2) • p.2.val
    rw [eq,one]; norm_num [boundaryPoint]

private theorem piece_onto : Function.Surjective (Sum.elim inner outer) := by
  intro z
  obtain ⟨⟨r,w⟩,rfl⟩ := diskRay_onto z
  rcases le_total r.val (1/2) with le|le
  · let t : Time := ⟨2*r.val,by constructor <;> linarith [r.property.1]⟩
    refine ⟨.inl (diskRay (t,w)),Subtype.ext ?_⟩
    change (1/2:ℝ) • ((2*r.val) • w.val)=r.val • w.val
    rw [smul_smul]; congr 1; ring
  · let t : Time := ⟨2*(1-r.val),by constructor <;> linarith [r.property.2]⟩
    refine ⟨.inr (t,w),congrArg diskRay (Prod.ext (Subtype.ext ?_) rfl)⟩
    change 1-2*(1-r.val)/2=r.val; ring

theorem cap_annulus (cap : RoundDisk → Space) (ec : IsEmbedding cap) (strip : Cylinder → Space)
    (es : IsEmbedding strip) (ends : ∀ w, strip (1,w)=cap (boundaryPoint w))
    (only : ∀ z p, cap z=strip p → p.1=1) :
    ∃ d : RoundDisk → Space, IsEmbedding d ∧ range d=range cap∪range strip ∧
      ∀ w, d (boundaryPoint w)=strip (0,w) := by
  have ci : Continuous inner := by unfold inner; fun_prop
  have co : Continuous outer := diskRay_cont.comp
    ((show Continuous (fun p : Cylinder => outerTime p.1) by unfold outerTime; fun_prop).prodMk continuous_snd)
  have across (z p) : inner z=outer p ↔ cap z=strip p := by
    rw [cross]
    rcases p with ⟨t,w⟩
    constructor
    · rintro ⟨one,hz⟩; change t=1 at one; subst t; exact (congrArg cap hz).trans (ends w).symm
    · intro eq; have one : t=1 := only _ _ eq; subst t
      exact ⟨rfl,ec.injective (eq.trans (ends w))⟩
  obtain ⟨d,ed,act⟩ := paste_embedding (Sum.elim inner outer) (ci.sumElim co) piece_onto
    (Sum.elim cap strip) (ec.continuous.sumElim es.continuous) (by
      rintro (x|x) (y|y)
      · exact inner_inj.eq_iff.trans ec.injective.eq_iff.symm
      · exact across x y
      · exact eq_comm.trans ((across y x).trans eq_comm)
      · exact outer_inj.eq_iff.trans es.injective.eq_iff.symm)
  refine ⟨d,ed,?_,fun w => ?_⟩
  · ext x; constructor
    · rintro ⟨u,rfl⟩; obtain ⟨p,rfl⟩ := piece_onto u; rw [act]
      cases p <;> first | exact .inl (mem_range_self _) | exact .inr (mem_range_self _)
    · rintro (⟨z,rfl⟩|⟨p,rfl⟩)
      · exact ⟨inner z,act (.inl z)⟩
      · exact ⟨outer p,act (.inr p)⟩
  · have one : outerTime 0=1 := Subtype.ext (by norm_num [outerTime])
    have edge : outer (0,w)=boundaryPoint w := by change diskRay (outerTime 0,w)=_; rw [one,diskRay_one]
    exact (congrArg d edge.symm).trans (act (.inr (0,w)))

end
end TrexagonTransfer.BandAnnulus
