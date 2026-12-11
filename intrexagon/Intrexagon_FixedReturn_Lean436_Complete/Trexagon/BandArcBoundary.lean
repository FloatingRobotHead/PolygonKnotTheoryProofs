import TrexagonCompat
import BandArcSource
import Mathlib.Order.CompleteLatticeIntervals

namespace TrexagonTransfer.SourceText.FixedPL
open Set Filter Topology Trefoil Trefoil.Tangle PlanarBand.Direct
noncomputable section

noncomputable def SingleBandArc (b : Sq → S) (D : Set S) : Prop :=
  Nonempty (Time ≃ₜ (range b ∩ D : Set S))

noncomputable def HalfArcAt {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ h : Time → X, IsEmbedding h ∧ h 0 = x ∧ range h ∈ 𝓝 x

private theorem halfArc_interval {t : Time} (atPoint : HalfArcAt t) : t = 0 ∨ t = 1 := by
  classical
  obtain ⟨h,eh,start,near⟩ := atPoint
  letI : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩
  rcases eh.continuous.strictMono_of_inj eh.injective with increasing | decreasing
  · left
    by_contra n
    have closureAt : t ∈ closure (Iio t) := by
      rw [closure_Iio' (a:=t) ⟨(0:Time),lt_of_le_of_ne bot_le (Ne.symm n)⟩]
      exact (le_rfl : t ≤ t)
    obtain ⟨_,⟨u,rfl⟩,less⟩ := mem_closure_iff_nhds.mp closureAt _ near
    exact (not_lt_of_ge (start ▸ increasing.monotone (show (0:Time) ≤ u from bot_le))) less
  · right
    by_contra n
    have closureAt : t ∈ closure (Ioi t) := by
      rw [closure_Ioi' (a:=t) ⟨(1:Time),lt_of_le_of_ne le_top n⟩]
      exact (le_rfl : t ≤ t)
    obtain ⟨_,⟨u,rfl⟩,more⟩ := mem_closure_iff_nhds.mp closureAt _ near
    exact (not_lt_of_ge (start ▸ decreasing.antitone (show (0:Time) ≤ u from bot_le))) more

theorem arcWithBoundary_of_halfArcs {b : Sq → S} {D : Set S} (arc : SingleBandArc b D)
    (hits : ∀ x : (range b ∩ D : Set S), x.val ∈ b '' squareRim → HalfArcAt x) :
    ArcWithBoundary b D := by
  obtain ⟨E⟩ := arc
  refine ⟨Subtype.val ∘ E,IsEmbedding.subtypeVal.comp E.isEmbedding,?_,?_⟩
  · rw [range_comp,E.surjective.range_eq,image_univ,Subtype.range_coe]
  · intro t on
    obtain ⟨h,eh,first,near⟩ := hits (E t) on
    apply halfArc_interval
    refine ⟨E.symm ∘ h,E.symm.isEmbedding.comp eh,by simp [first],?_⟩
    rw [range_comp]
    have atT := E.symm.isOpenMap.image_mem_nhds near
    simpa using! atT

noncomputable def BoundaryCrossingChart (b : Sq → S) (D : Set S) (x : S) : Prop :=
  ∃ (U : Set S) (hx : x ∈ U), IsOpen U ∧ ∃ H : U ≃ₜ Space,
    H ⟨x,hx⟩ = 0 ∧
    (∀ y : U, y.val ∈ range b ↔ (H y) 0 = 0 ∧ 0 ≤ (H y) 2) ∧
    (∀ y : U, y.val ∈ D ↔ (H y) 1 = 0)

theorem halfArc_of_crossingChart {b : Sq → S} {D : Set S}
    (x : (range b ∩ D : Set S)) (chart : BoundaryCrossingChart b D x.val) :
    HalfArcAt x := by
  obtain ⟨U,hx,op,H,center,band,sphere⟩ := chart
  let axis (t : ℝ) : Space := !₂[0,0,t]
  have ca : Continuous axis := by
    have cvec : Continuous (fun t : ℝ => (![0,0,t] : Fin 3 → ℝ)) := by
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp cvec
  let z (t : Time) := H.symm (axis t.val)
  have hz (t : Time) : H (z t) = axis t.val := H.apply_symm_apply _
  have belongs (t : Time) : (z t).val ∈ range b ∩ D :=
    ⟨(band _).mpr (by rw [hz]; exact ⟨rfl,t.property.1⟩),(sphere _).mpr (by rw [hz]; rfl)⟩
  let h (t : Time) : (range b ∩ D : Set S) := ⟨(z t).val,belongs t⟩
  have ch : Continuous h := (continuous_subtype_val.comp (H.symm.continuous.comp
    (ca.comp continuous_subtype_val))).subtype_mk _
  have eh : IsEmbedding h := (ch.isClosedEmbedding (by
    intro t s eq
    have same : z t = z s := Subtype.ext (congrArg (fun q : (range b ∩ D : Set S) => q.val) eq)
    apply Subtype.ext
    exact congrArg (fun q : Space => q 2) ((hz t).symm.trans ((congrArg H same).trans (hz s))))).isEmbedding
  have start : h 0 = x := by
    apply Subtype.ext
    have zero : axis (0:Time).val = 0 := by ext j; fin_cases j <;> rfl
    have e : z 0 = ⟨x.val,hx⟩ := H.injective ((hz 0).trans (zero.trans center.symm))
    exact congrArg (fun q : U => q.val) e
  refine ⟨h,eh,start,?_⟩
  let W := {y : U | (H y) 2 < 1}
  have ow : IsOpen W := isOpen_lt (((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous).comp H.continuous) continuous_const
  have contains : (⟨x.val,hx⟩ : U) ∈ W := by
    change (H _) 2 < 1
    rw [center]
    norm_num
  have nh : (Subtype.val ⁻¹' (Subtype.val '' W) : Set (range b ∩ D : Set S)) ∈ 𝓝 x :=
    ((op.isOpenEmbedding_subtypeVal.isOpenMap _ ow).preimage continuous_subtype_val).mem_nhds
      ⟨⟨_,hx⟩,contains,rfl⟩
  apply mem_of_superset nh
  rintro y ⟨q,hq,eq⟩
  have bq := (band q).mp (eq.symm ▸ y.property.1)
  have dq := (sphere q).mp (eq.symm ▸ y.property.2)
  let t : Time := ⟨(H q) 2,bq.2,le_of_lt hq⟩
  have same : axis t.val = H q := by
    ext j
    fin_cases j
    · exact bq.1.symm
    · exact dq.symm
    · rfl
  exact ⟨t,Subtype.ext ((congrArg Subtype.val (H.injective ((hz t).trans same))).trans eq)⟩

theorem arcWithBoundary_of_crossings {b : Sq → S} {D : Set S} (arc : SingleBandArc b D)
    (charts : ∀ x ∈ range b ∩ D, x ∈ b '' squareRim → BoundaryCrossingChart b D x) :
    ArcWithBoundary b D :=
  arcWithBoundary_of_halfArcs arc (fun x on => halfArc_of_crossingChart x (charts x x.property on))

end
end TrexagonTransfer.SourceText.FixedPL
