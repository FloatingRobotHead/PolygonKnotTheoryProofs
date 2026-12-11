import TrexagonCompat
import Trefoil.ProtectedRectangleNarrowing
import Trefoil.RailBandSeparator

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology
open scoped Topology
open private unique_level_on_thin_strip from Trefoil.ThinBandSpanningArc
noncomputable section

theorem standard_span_of_transverse_rail (J : (ℝ × ℂ) ≃ₜ Space) (W : Space ≃ₜ Space)
    {T : Set Space} (tc : IsClosed T) (tn : T.Nonempty) {s r : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (fiberClear : ∀ z u v : Time, J (coord (z,u))∈T → W (J (coord (z,v)))∉sphere 0 r)
    (one : ∀ z∈Icc (0:ℝ) 1, ‖W (J (z,0))‖=r ↔ z=s)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (J p)‖) L (s,0))
    (trans : L (1,0)≠0) :
    ∃ (V : Space ≃ₜ Space) (P : Span (J ∘ coord) V r) (D : (ℝ × ℂ) →L[ℝ] ℝ),
      EqOn V W T ∧ HasStrictFDerivAt (fun p => ‖V (J p)‖) D ((P.arc 0).1.val,0) ∧ D (1,0)≠0 := by
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℂ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let f (p : ℝ × ℝ) := ‖W (J (A p))‖-r
  have cf : Continuous f := ((W.continuous.comp (J.continuous.comp A.continuous)).norm).sub continuous_const
  have axis (z : ℝ) : A (0,z)=(z,0) := by simp [A]
  have dA : HasStrictFDerivAt f (L.comp A) (0,s) := by
    apply HasStrictFDerivAt.sub_const
    exact ((axis s) ▸ der).comp (0,s) A.hasStrictFDerivAt
  obtain ⟨g,g0,_,graph⟩ := unique_level_on_thin_strip f cf hs
    (fun z hz => by simpa only [f,axis,sub_eq_zero] using! one z hz) dA
    (show (L.comp A) (0,1)≠0 by simpa [axis] using! trans)
  obtain ⟨η,ηp,thin⟩ := Metric.mem_nhds_iff.mp graph
  let levels := (W ∘ J ∘ coord) ⁻¹' sphere 0 r
  have levelClosed : IsClosed levels := isClosed_sphere.preimage
    (W.continuous.comp (J.continuous.comp (by unfold coord; fun_prop)))
  let Z := Prod.fst '' levels
  have zc : IsCompact Z := levelClosed.isCompact.image continuous_fst
  let mark : Time := ⟨s,Ioo_subset_Icc_self hs⟩
  have atMark : mark∈Z := ⟨(mark,0),mem_sphere_zero_iff_norm.mpr ((one s mark.property).mpr rfl),rfl⟩
  obtain ⟨H,d,ds,dη,fix,ax,seg,narrow,smooth⟩ := narrow_protected_rectangle Z zc atMark
    (J ⁻¹' T) (tc.preimage J.continuous) (J.surjective.nonempty_preimage.mpr tn)
    (fun z ⟨⟨_,v⟩,hit,rfl⟩ u hp => fiberClear _ u v hp hit) ηp
  let V := J.symm.trans (H.trans (J.trans W))
  have val (p : ℝ × ℂ) : V (J p)=W (J (H p)) := by simp [V]
  have keep : EqOn V W T := by
    intro x hx
    obtain ⟨p,rfl⟩ := J.surjective x
    rw [val,fix p hx]
  have rad (u : Time) : d*u.val∈ball (0:ℝ) η := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ds.1.le u.property.1)]
    exact (mul_le_of_le_one_right ds.1.le u.property.2).trans_lt dη
  let k (u : Time) : Time := ⟨g (d*u.val),Ioo_subset_Icc_self (thin (rad u)).2.1⟩
  let arc : C(Time,Time × Time) := ⟨fun u => (k u,u),by
    apply Continuous.prodMk _ continuous_id
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr (fun u => (thin (rad u)).1.comp
      (f:=fun u : Time => d*u.val) (continuous_const.mul continuous_subtype_val).continuousAt)⟩
  have physical (z u : Time) : V (J (coord (z,u)))∈sphere 0 r ↔ z=k u := by
    constructor
    · intro hit
      rw [val] at hit
      obtain ⟨v,hv⟩ := seg z u
      rw [hv] at hit
      have atZ : z∈Z := ⟨(z,v),hit,rfl⟩
      rw [←hv] at hit
      have loc := narrow z atZ u
      rw [loc,mem_sphere_zero_iff_norm] at hit
      apply Subtype.ext
      exact ((thin (rad u)).2.2 z.val z.property).mp (sub_eq_zero.mpr hit)
    · rintro rfl
      have hit := ((thin (rad u)).2.2 (k u).val (k u).property).mpr rfl
      let v : Time := ⟨d*u.val,⟨mul_nonneg ds.1.le u.property.1,
        (mul_le_of_le_one_left u.property.1 ds.2).trans u.property.2⟩⟩
      have atZ : k u∈Z := ⟨(k u,v),mem_sphere_zero_iff_norm.mpr (sub_eq_zero.mp hit),rfl⟩
      rw [val,narrow _ atZ u,mem_sphere_zero_iff_norm]
      exact sub_eq_zero.mp hit
  let P : Span (J ∘ coord) V r :=
    { arc := arc
      embedding := (arc.continuous.isClosedEmbedding (fun a b h => congrArg Prod.snd h)).isEmbedding
      start := rfl
      finish := rfl
      interior := fun u h0 h1 => ⟨lt_of_le_of_ne u.property.1 (fun e => h0 (Subtype.ext e.symm)),
        lt_of_le_of_ne u.property.2 (fun e => h1 (Subtype.ext e))⟩
      hit := by
        rintro ⟨z,u⟩
        change V (J (coord (z,u)))∈sphere 0 r ↔ _
        rw [physical]
        constructor
        · rintro rfl; exact mem_range_self u
        · rintro ⟨v,h⟩
          have eq : v=u := congrArg Prod.snd h
          subst u
          exact (congrArg Prod.fst h).symm }
  have hit0 : (P.arc 0).1.val=s := by change g (d*(0:Time).val)=s; simpa using! g0
  have hd := smooth.hasStrictFDerivAt_fderiv (by norm_num)
  have col : (fderiv ℝ H (s,0)) (1,0)=(1,0) := by
    have path : HasDerivAt (fun z : ℝ => (z,(0:ℂ))) (1,0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
    have path' := hd.hasFDerivAt.comp_hasDerivAt s path
    have eq : ((fun p => H p) ∘ fun z : ℝ => (z,(0:ℂ)))=(fun z => (z,0)) := funext (ax ·)
    rw [eq] at path'
    exact path'.unique path
  refine ⟨V,P,L.comp (fderiv ℝ H (s,0)),keep,?_,?_⟩
  · rw [hit0]
    have first : HasStrictFDerivAt (fun p => ‖W (J p)‖) L (H (s,0)) := by rw [ax]; exact der
    exact (first.comp (s,0) hd).congr_of_eventuallyEq (Eventually.of_forall (fun p => congrArg norm (val p).symm))
  · simpa only [ContinuousLinearMap.comp_apply,col] using! trans

end
end Trefoil.Tangle.BandTrim
