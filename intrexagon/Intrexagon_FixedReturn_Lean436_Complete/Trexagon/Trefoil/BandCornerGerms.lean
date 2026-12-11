import TrexagonCompat
import Trefoil.OrdinaryBandPresentation

namespace Trefoil.Tangle
open Set Filter Metric Topology
open scoped Topology
noncomputable section
open private straightCoordinates strandExtension strandExtension_ne from Trefoil.OrdinaryBandCollar
open private nonzero_of_model from Trefoil.IsolatedBandSphere
open private strand_in_disk from CrossingBands

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

noncomputable def continuedBandBox (s : ℝ) (h : C.height s≠0) : (ℝ × ℂ) ≃ₜ Space :=
  (straightCoordinates (C.height s) h).trans (C.box s)

private noncomputable def materialPoint (q : Time × Time) : ℝ × ℂ := (q.1.val,(q.2.val:ℂ))

private theorem knot_in_closed_fiber (s : ℝ) (hk : C.height s≠0)
    (trace : ∀ z : Time, ∀ y : ℂ, ‖y‖≤1 →
      (C.box s (z.val,y)∈E.D.family s ↔ y=0 ∨ y=crossingStrand (C.height s) z))
    (z : Time) (y : ℂ) (hy : ‖y*strandExtension (C.height s) z.val‖≤1) :
    C.continuedBandBox s hk (z.val,y)∈E.D.family s ↔ y=0 ∨ y=1 := by
  let k := C.height s
  change C.box s (z.val,y*strandExtension k z.val)∈_ ↔ _
  rw [trace z _ hy]
  change y*strandExtension k z.val=0 ∨ y*strandExtension k z.val=strandExtension k z.val ↔ _
  have nz := strandExtension_ne hk z.val
  constructor
  · rintro (h|h)
    · exact .inl ((mul_eq_zero.mp h).resolve_right nz)
    · exact .inr (mul_right_cancel₀ nz (h.trans (one_mul _).symm))
  · rintro (rfl|rfl) <;> simp

theorem standard_band_away_from_corners :
    ∀ᶠ s in 𝓝[≠] E.b, ∃ h : C.height s≠0,
      let J := C.continuedBandBox s h
      ∃ U : Set (ℝ × ℂ), IsOpen U ∧
        (∀ q : Time × Time, J (q.1.val,(q.2.val:ℂ))=(C.box s ∘ chordBand (C.height s)) q) ∧
        (∀ q : Time × Time, (q.1.val,(q.2.val:ℂ))∈U ↔
          (q.1≠0 ∧ q.1≠1) ∨ (q.2≠0 ∧ q.2≠1)) ∧
        ∀ p∈U, J p∈E.D.family s ↔ p.2=0 ∨ p.2=1 := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have win : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.L E.R := isOpen_Ioo.mem_nhds
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  filter_upwards [C.local_tangle,(small.and (C.cylinder_trace.and win)).filter_mono nhdsWithin_le_nhds]
    with s model hs
  let k := C.height s
  have hk : k≠0 := nonzero_of_model model
  let J := C.continuedBandBox s hk
  let A := straightCoordinates k hk
  let sides : Set (ℝ × ℂ) := {p | p.2=0 ∨ p.2=1}
  have closedSides : IsClosed sides :=
    (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)
  have compactK : IsCompact (E.D.family s) := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self hs.2.2)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
  let mid := Prod.fst ⁻¹' Ioo (0:ℝ) 1 ∩ A ⁻¹' (Prod.snd ⁻¹' ball (0:ℂ) 1)
  let off := sidesᶜ ∩ J ⁻¹' (E.D.family s)ᶜ
  have narrow (z u : Time) : ‖(u.val:ℂ)*strandExtension k z.val‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans_lt (strand_in_disk hs.1 z)
  have edgeVals (u : Time) : ((u.val:ℂ)=0 ∨ (u.val:ℂ)=1) ↔ u=0 ∨ u=1 := by
    constructor
    · exact fun h => h.imp (fun v => Subtype.ext (Complex.ofReal_injective v)) (fun v => Subtype.ext (Complex.ofReal_injective v))
    · rintro (rfl|rfl) <;> simp
  refine ⟨hk,mid ∪ off,((isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_ball.preimage continuous_snd).preimage A.continuous)).union
    (closedSides.isOpen_compl.inter (compactK.isClosed.isOpen_compl.preimage J.continuous)),
    fun _ => rfl,?_,?_⟩
  · rintro ⟨z,u⟩
    have long : z.val∈Ioo (0:ℝ) 1 ↔ z≠0 ∧ z≠1 := by
      constructor
      · rintro ⟨l,r⟩
        exact ⟨fun h => l.ne' (congrArg Subtype.val h),fun h => r.ne (congrArg Subtype.val h)⟩
      · rintro ⟨l,r⟩
        exact ⟨lt_of_le_of_ne z.property.1 (fun h => l (Subtype.ext h.symm)),lt_of_le_of_ne z.property.2
          (fun h => r (Subtype.ext h))⟩
    have knot := (C.knot_in_closed_fiber s hk hs.2.1 z (u.val:ℂ) (narrow z u).le).trans (edgeVals u)
    change ((z.val∈Ioo (0:ℝ) 1 ∧ _) ∨ (¬((u.val:ℂ)=0 ∨ (u.val:ℂ)=1)) ∧
      J (z.val,(u.val:ℂ))∉E.D.family s) ↔ _
    rw [long,edgeVals,knot]
    have disk : (A (z.val,(u.val:ℂ))).2∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (narrow z u)
    tauto
  · rintro ⟨z,y⟩ (hm|away)
    · exact C.knot_in_closed_fiber s hk hs.2.1 ⟨z,Ioo_subset_Icc_self hm.1⟩ y (mem_ball_zero_iff.mp hm.2).le
    · exact ⟨fun h => (away.2 h).elim,fun h => (away.1 h).elim⟩

theorem standard_band_sum_of_four_corner_germs :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ h : C.height s≠0,
      (∀ q : Time × Time, (q.1=0 ∨ q.1=1) → (q.2=0 ∨ q.2=1) →
        ∀ᶠ p in 𝓝 (q.1.val,(q.2.val:ℂ)), C.continuedBandBox s h p∈E.D.family s ↔ p.2=0 ∨ p.2=1) →
      IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) := by
  filter_upwards [C.standard_band_away_from_corners,C.standard_band_sum_of_neighborhood] with s result assemble
  rintro h corners
  obtain ⟨_,U,op,rectangle,except,rails⟩ := result
  let J := C.continuedBandBox s h
  let good : Set (ℝ × ℂ) := {p | J p∈E.D.family s ↔ p.2=0 ∨ p.2=1}
  apply assemble
  refine ⟨J,interior good,isOpen_interior,?_,fun p hp => (show p∈good from interior_subset hp)⟩
  intro q
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_,rectangle q⟩
  by_cases inU : materialPoint q∈U
  · exact mem_of_superset (op.mem_nhds inU) rails
  · have bad := mt (except q).2 inU
    push_neg at bad
    have ends {v : Time} (b : v≠0 → v=1) : v=0 ∨ v=1 := or_iff_not_imp_left.mpr b
    exact corners q (ends bad.1) (ends bad.2)

theorem standard_band_sum_of_exterior_corner_germs :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ h : C.height s≠0,
      (∀ q : Time × Time, (q.1=0 ∨ q.1=1) → (q.2=0 ∨ q.2=1) →
        ∀ᶠ p in 𝓝 (q.1.val,(q.2.val:ℂ)), p.1∉Icc (0:ℝ) 1 →
          (C.continuedBandBox s h p∈E.D.family s ↔ p.2=0 ∨ p.2=1)) →
      IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.standard_band_sum_of_four_corner_germs,
    (C.cylinder_trace.and small).filter_mono nhdsWithin_le_nhds] with s assemble hs
  intro hk outer
  apply assemble hk
  rintro ⟨z,u⟩ hz hu
  let A := straightCoordinates (C.height s) hk
  have width : ‖(A (z.val,(u.val:ℂ))).2‖<1 := by
    change ‖(u.val:ℂ)*crossingStrand (C.height s) z‖<1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans_lt (strand_in_disk hs.2 z)
  have near : ∀ᶠ p in 𝓝 (z.val,(u.val:ℂ)), ‖(A p).2‖<1 :=
    (continuous_snd.comp A.continuous).norm.continuousAt.eventually_lt_const width
  filter_upwards [near,outer (z,u) hz hu] with p disk outside
  by_cases inside : p.1∈Icc (0:ℝ) 1
  · exact C.knot_in_closed_fiber s hk hs.1 ⟨p.1,inside⟩ p.2 disk.le
  · exact outside inside

end MarkedCrossingChart
end
end Trefoil.Tangle
