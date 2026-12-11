module

public import KnotRemanence.PolygonCircle
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {I E : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def CyclicPolygon.clockHomeomorph (P : CyclicPolygon I E) (a : I) :
    CyclicEdgeDomain P.next ≃ₜ AddCircle (Fintype.card I : ℝ) :=
  IsEmbedding.toHomeomorphOfSurjective
    ((P.polygonClock_continuous a).isClosedEmbedding (P.polygonClock_bijective a).1).isEmbedding
    (P.polygonClock_bijective a).2

def CyclicPolygon.periodicParam (P : CyclicPolygon I E) (a : I) (t : ℝ) : E :=
  P.realization ((P.clockHomeomorph a).symm ((Fintype.card I : ℝ)*t : ℝ))

theorem CyclicPolygon.card_pos_real (P : CyclicPolygon I E) :
    0 < (Fintype.card I : ℝ) := by
  exact_mod_cast (show 0 < Fintype.card I by have := P.at_least_three; omega)

def CyclicPolygon.edgeTime (P : CyclicPolygon I E) (a i : I) (s : ℝ) : ℝ :=
  (((P.orbitEnumeration a).symm i).val + s) / (Fintype.card I : ℝ)

theorem CyclicPolygon.periodicParam_edge (P : CyclicPolygon I E) (a i : I)
    (s : unitInterval) :
    P.periodicParam a (P.edgeTime a i s) =
      AffineMap.lineMap (P.point i) (P.point (P.next i)) (s : ℝ) := by
  have hc := (P.card_pos_real).ne'
  have ht : (Fintype.card I : ℝ) * P.edgeTime a i s =
      (((P.orbitEnumeration a).symm i).val : ℝ) + s := by
    unfold edgeTime
    field_simp
  unfold periodicParam
  rw [ht]
  change P.realization ((P.clockHomeomorph a).symm
    ((P.clockHomeomorph a) (Quotient.mk _ (i,s)))) = _
  exact congrArg P.realization ((P.clockHomeomorph a).symm_apply_apply
    (Quotient.mk _ (i,s) : CyclicEdgeDomain P.next))

theorem CyclicPolygon.periodicParam_continuous (P : CyclicPolygon I E) (a : I) :
    Continuous (P.periodicParam a) :=
  P.realization_continuous.comp ((P.clockHomeomorph a).symm.continuous.comp
    ((AddCircle.continuous_mk' (Fintype.card I : ℝ)).comp (continuous_const.mul continuous_id)))

theorem CyclicPolygon.periodicParam_periodic (P : CyclicPolygon I E) (a : I) :
    Function.Periodic (P.periodicParam a) 1 := by
  intro t
  unfold periodicParam
  congr 2
  rw [mul_add,mul_one]
  exact AddCircle.coe_add_period _ _

theorem CyclicPolygon.periodicParam_injOn (P : CyclicPolygon I E) (a : I)
    (hp : P.HasSimpleEdges) : InjOn (P.periodicParam a) (Ico (0:ℝ) 1) := by
  let : Fact (0 < (Fintype.card I : ℝ)) := ⟨P.card_pos_real⟩
  intro s hs t ht he
  have h := (P.clockHomeomorph a).symm.injective (P.realization_injective hp he)
  have hm (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) :
      (Fintype.card I : ℝ)*u ∈ Ico 0 (0+(Fintype.card I : ℝ)) :=
    ⟨mul_nonneg P.card_pos_real.le hu.1, by simpa using mul_lt_mul_of_pos_left hu.2 P.card_pos_real⟩
  exact mul_left_cancel₀ P.card_pos_real.ne'
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hm s hs) (hm t ht)).mp h)

theorem CyclicPolygon.edgeTime_mem_Ico (P : CyclicPolygon I E) (a i : I)
    {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : P.edgeTime a i s ∈ Ico (0:ℝ) 1 := by
  have hi : (((P.orbitEnumeration a).symm i).val : ℝ)+1 ≤ Fintype.card I := by
    exact_mod_cast ((P.orbitEnumeration a).symm i).isLt
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs.1) P.card_pos_real.le,
    (div_lt_one P.card_pos_real).mpr (by linarith [hs.2])⟩

theorem CyclicPolygon.edgeTime_mem_Ioo (P : CyclicPolygon I E) (a i : I)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : P.edgeTime a i s ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs.1) P.card_pos_real,
    (P.edgeTime_mem_Ico a i (Ioo_subset_Ico_self hs)).2⟩

theorem CyclicPolygon.exists_edgeTime (P : CyclicPolygon I E) (a : I)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ (i : I) (s : unitInterval), (s : ℝ) < 1 ∧ t = P.edgeTime a i s := by
  let : Fact (0 < (Fintype.card I : ℝ)) := ⟨P.card_pos_real⟩
  obtain ⟨x,hx⟩ := (P.polygonClock_bijective a).2
    (((Fintype.card I : ℝ)*t : ℝ) : AddCircle (Fintype.card I : ℝ))
  induction x using Quotient.inductionOn with | h x => ?_
  let y := edgeNormalize P.next x
  have hy : y.2 ≠ 1 := by
    by_cases h : x.2 = 1 <;> simp [y,edgeNormalize,h]
  have hs : (y.2 : ℝ) < 1 := lt_of_le_of_ne y.2.property.2
    (fun h => hy (Subtype.ext h))
  refine ⟨y.1,y.2,hs,?_⟩
  have he : P.edgeClock a y = ((Fintype.card I : ℝ)*t : ℝ) :=
    (P.edgeClock_normalize a x).trans hx
  have hm : (Fintype.card I : ℝ)*t ∈ Ico 0 (0+(Fintype.card I : ℝ)) :=
    ⟨mul_nonneg P.card_pos_real.le ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 P.card_pos_real⟩
  have hn : (((P.orbitEnumeration a).symm y.1).val : ℝ)+(y.2 : ℝ) ∈
      Ico 0 (0+(Fintype.card I : ℝ)) := by
    have hi : (((P.orbitEnumeration a).symm y.1).val : ℝ)+1 ≤ Fintype.card I := by
      exact_mod_cast ((P.orbitEnumeration a).symm y.1).isLt
    exact ⟨add_nonneg (Nat.cast_nonneg _) y.2.property.1, by linarith⟩
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hn hm).mp he
  unfold edgeTime
  exact (eq_div_iff P.card_pos_real.ne').mpr (by linarith)

theorem CyclicPolygon.edgeTime_start (P : CyclicPolygon I E) (a : I) (s : ℝ) :
    P.edgeTime a a s = s/(Fintype.card I : ℝ) := by
  have h : (P.orbitEnumeration a).symm a = ⟨0,by have := P.at_least_three; omega⟩ := by
    apply (P.orbitEnumeration a).injective
    rw [Equiv.apply_symm_apply,P.orbitEnumeration_apply]
    rfl
  simp [edgeTime,h]

theorem CyclicPolygon.periodicParam_initial (P : CyclicPolygon I E) (a : I)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (Fintype.card I : ℝ)⁻¹) :
    P.periodicParam a t = P.point a + t • ((Fintype.card I : ℝ) •
      (P.point (P.next a)-P.point a)) := by
  have hmul : (Fintype.card I : ℝ)*t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht.2 P.card_pos_real.le
    simpa [P.card_pos_real.ne'] using h
  let s : unitInterval := ⟨(Fintype.card I : ℝ)*t,
    mul_nonneg P.card_pos_real.le ht.1,hmul⟩
  have hs : P.edgeTime a a s = t := by
    rw [P.edgeTime_start]
    exact mul_div_cancel_left₀ _ P.card_pos_real.ne'
  rw [← hs,P.periodicParam_edge]
  rw [hs]
  simp only [AffineMap.lineMap_apply_module,s,smul_smul]
  module

theorem CyclicPolygon.periodicParam_zero (P : CyclicPolygon I E) (a : I) :
    P.periodicParam a 0 = P.point a := by
  rw [P.periodicParam_initial a ⟨le_rfl,inv_nonneg.mpr P.card_pos_real.le⟩]
  simp

theorem CyclicPolygon.periodicParam_trace (P : CyclicPolygon I E) (a : I) :
    P.periodicParam a '' Icc (0:ℝ) 1 = P.trace := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rw [← P.realization_range]
    exact ⟨_,rfl⟩
  · rintro z ⟨i,hi⟩
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨s,hs,rfl⟩ := hi
    refine ⟨P.edgeTime a i s,?_,P.periodicParam_edge a i ⟨s,hs⟩⟩
    have hi : (((P.orbitEnumeration a).symm i).val : ℝ)+1 ≤ Fintype.card I := by
      exact_mod_cast ((P.orbitEnumeration a).symm i).isLt
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs.1) P.card_pos_real.le,
      (div_le_one P.card_pos_real).mpr (by linarith [hs.2])⟩

/-- On the interior of each actual edge the periodic traversal has its
expected constant velocity. This supplies tangent data for crossing signs. -/
theorem CyclicPolygon.periodicParam_hasDerivAt (P : CyclicPolygon I E) (a i : I)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (P.periodicParam a)
      ((Fintype.card I : ℝ) • (P.point (P.next i)-P.point i)) (P.edgeTime a i s) := by
  let n : ℝ := Fintype.card I
  let k : ℝ := ((P.orbitEnumeration a).symm i).val
  let t := P.edgeTime a i s
  have hn : n ≠ 0 := P.card_pos_real.ne'
  have ht : n*t-k = s := by
    dsimp [t,CyclicPolygon.edgeTime,n,k]
    field_simp [P.card_pos_real.ne']
    ring
  have hd : HasDerivAt (fun u : ℝ => P.point i+(n*u-k) • (P.point (P.next i)-P.point i))
      (n • (P.point (P.next i)-P.point i)) t :=
    by simpa only [mul_one,id_eq] using
      ((((hasDerivAt_id t).const_mul n).sub_const k).smul_const
        (P.point (P.next i)-P.point i)).const_add (P.point i)
  apply hd.congr_of_eventuallyEq
  have hc : Continuous (fun u : ℝ => n*u-k) := (continuous_const.mul continuous_id).sub continuous_const
  have hm : n*t-k ∈ Ioo (0:ℝ) 1 := ht ▸ hs
  filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds hm)] with u hu
  have he : P.edgeTime a i (n*u-k) = u := by
    change (k+(n*u-k))/n = u
    field_simp [hn]
    ring
  have hv := P.periodicParam_edge a i ⟨n*u-k,Ioo_subset_Icc_self hu⟩
  rw [he] at hv
  rw [hv,AffineMap.lineMap_apply_module]
  module

end
end KnotRemanence
