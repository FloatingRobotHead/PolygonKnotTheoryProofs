import TrexagonCompat
import FocusPhysicalAffineChart
import MarkedFocusCollarTransport

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
open private inset inset_family affine_chord_injective from Trefoil.LocalCrossingBox
open private end_strand_norm from MarkedChordEvent

private theorem inset_affine_zero (h : ℝ) (hp : 0<h) (p q : ℝ × ℂ) (u : ℝ) :
    inset h 0 hp ((1-u) • p+u • q) = (1-u) • inset h 0 hp p+u • inset h 0 hp q := by
  apply Prod.ext
  · change 1/2+h*((1-u)*p.1+u*q.1-1/2)=
      (1-u)*(1/2+h*(p.1-1/2))+u*(1/2+h*(q.1-1/2))
    ring
  · apply Complex.ext <;> simp [inset,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

set_option maxHeartbeats 1600000 in

theorem affine_marked_local_chord_box_at (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (openW : IsOpen W) (contains : edge (K.curve l) (K.curve r) v₀ ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
      height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
      Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
      (∀ p q u, box b ((1-u) • p+u • q)=edge (box b p) (box b q) u) ∧
      (∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W ∧ ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ y=0) ∧
        (box s (z.val,y) ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (height s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      ∃ ρ>0, ∃ shift g : C(ℝ,ℝ), shift b=0 ∧ g b=1 ∧
        ∀ᶠ s in 𝓝 b, ∀ z : Time,
          let i := v₀+shift s+ρ*(1-2*(z:ℝ))
          let v := (w+ρ*(1-2*(z:ℝ)))/g s
          i∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧
          box s (z.val,0)=edge (K.curve l) (K.curve r) i ∧
          box s (z.val,crossingStrand (height s) z)=edge (K.curve a) (K.curve s) v := by
  obtain ⟨chart,e,shift,g,k,he,sb,gb,kb,forward,back,eventAffine,aff,segments,models⟩ :=
    actual_chord_tangles_affine_at K hv₀ hw hit independent
  let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
  have atMid := (segments.self_of_nhds mid).2.2.1
  have co : chart b (edge (K.curve l) (K.curve r) v₀) = ((1/2:ℝ),(0:ℂ)) := by
    simpa [mid,sb] using! atMid
  have center : (chart b).symm ((1/2:ℝ),(0:ℂ)) ∈ W := by rwa [←co,(chart b).symm_apply_apply]
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhds_iff.mp (((chart b).symm.continuous.continuousAt).eventually (openW.mem_nhds center))
  let h := min δ 1 / 2
  have hp : 0 < h := half_pos (lt_min hδ zero_lt_one)
  have hδ' : h < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left ..)
  have h1 : h < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right ..)
  let box (s : ℝ) := (inset h (k s) hp).trans (chart s).symm
  let height : C(ℝ,ℝ) := ⟨fun s => k s/h,k.continuous.div_const h⟩
  have hzero : height b = 0 := by simp [height,kb]
  have fam := inset_family h hp k
  have cf : Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) :=
    back.comp (continuous_fst.prodMk fam.1)
  have ci : Continuous (fun v : ℝ × Space => (box v.1).symm v.2) :=
    fam.2.comp (continuous_fst.prodMk forward)
  have localBox : ∀ᶠ s in 𝓝 b, MapsTo (box s) cylinder W := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).eventually_forall_of_forall_eventually
    intro y hy
    apply cf.continuousAt.eventually (openW.mem_nhds ?_)
    apply near
    have yn : ‖y.2‖ ≤ 1 := by simpa using! hy.2
    have coord : inset h (k b) hp y = (1/2+h*(y.1-1/2),h • y.2) := by
      refine Prod.ext ?_ ?_
      · rfl
      apply Complex.ext <;> simp [inset,kb,Complex.real_smul]
    change dist (inset h (k b) hp y) ((1/2:ℝ),(0:ℂ)) < δ
    rw [coord,Prod.dist_eq,max_lt_iff]
    constructor
    · change |1/2+h*(y.1-1/2)-1/2| < δ
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hp]
      apply lt_of_le_of_lt (mul_le_of_le_one_right hp.le ?_) hδ'
      exact abs_le.mpr ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
    · rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_le_of_le_one_right hp.le yn).trans_lt hδ'
  let slice (z : Time) : Time := ⟨1/2+h*(z.val-1/2), by
    constructor <;> nlinarith [mul_nonneg hp.le z.property.1,
      mul_nonneg hp.le (sub_nonneg.mpr z.property.2)]⟩
  have sec (s) (z : Time) : inset h (k s) hp (z.val,0) = ((slice z).val,0) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Complex.ext <;> simp [inset]
  have ret (s) (z : Time) : inset h (k s) hp (z.val,crossingStrand (height s) z) =
      ((slice z).val,crossingStrand (k s) (slice z)) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Complex.ext <;> dsimp [inset,crossingStrand,slice,height] <;> field_simp [hp.ne'] <;> ring
  refine ⟨box,height,hzero,cf,ci,?_,?_,?_,e*h,mul_pos he hp,shift,g,sb,gb,?_⟩
  · intro p q u
    change (chart b).symm (inset h (k b) hp ((1-u) • p+u • q)) =
      edge ((chart b).symm (inset h (k b) hp p)) ((chart b).symm (inset h (k b) hp q)) u
    rw [kb,inset_affine_zero]
    apply (chart b).injective
    rw [Homeomorph.apply_symm_apply,eventAffine,
      Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  · filter_upwards [segments,localBox] with s seen safe
    refine ⟨safe,?_⟩
    intro z y _
    let c := slice z
    let u := e*(1-2*(c:ℝ))
    let i := v₀+shift s+u
    let v := (w+u)/g s
    obtain ⟨ii,vv,left,right⟩ := seen c
    have lookup (p q : Space) (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1) (Y : ℂ)
        (E : chart s (edge p q m) = inset h (k s) hp (z.val,Y))
        (hits : ∀ c : Time, ∃ t, (chart s (edge p q t)).1 = c.val) :
        box s (z.val,y) ∈ edge p q '' Icc 0 1 ↔ y=Y := by
      have inj := affine_chord_injective (chart s) p q (aff s p q) hits
      have atBox : chart s (box s (z.val,y)) = inset h (k s) hp (z.val,y) :=
        (chart s).apply_symm_apply _
      constructor
      · rintro ⟨t,_,ht⟩
        have H := (congrArg (chart s) ht).trans atBox
        have tm : t = m := inj ((congrArg Prod.fst H).trans (congrArg Prod.fst E).symm)
        subst t
        exact congrArg Prod.snd ((inset h (k s) hp).injective (H.symm.trans E))
      · rintro rfl
        exact ⟨m,Ioo_subset_Icc_self hm,(chart s).injective (E.trans atBox.symm)⟩
    exact ⟨lookup _ _ i ii 0 (left.trans (sec s z).symm)
      (fun c => ⟨_,congrArg Prod.fst (seen c).2.2.1⟩),
      lookup _ _ v vv _ (right.trans (ret s z).symm) (fun c => ⟨_,congrArg Prod.fst (seen c).2.2.2⟩)⟩
  · have small := height.continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show height b ∈ Ioo (-(1/4):ℝ) (1/4) by norm_num [hzero]))
    filter_upwards [models,nhdsWithin_le_nhds small] with s model hsmall
    have sameSign : (0 < height s) ↔ b<s := (div_pos_iff_of_pos_right hp).trans model.1
    have nz : height s ≠ 0 := div_ne_zero model.2.1 hp.ne'
    simpa only [←sameSign] using! crossing_strand_model (abs_lt.mpr hsmall) nz
  · filter_upwards [segments] with s haveSeg
    intro z
    have changeScale : e*(1-2*((slice z):ℝ))=e*h*(1-2*(z:ℝ)) := by dsimp [slice]; ring
    obtain ⟨ii,vv,left,right⟩ := haveSeg (slice z)
    simp only [changeScale] at ii vv left right
    refine ⟨ii,vv,?_,?_⟩
    · apply (chart s).injective
      exact ((chart s).apply_symm_apply _).trans ((sec s z).trans left.symm)
    · apply (chart s).injective
      exact ((chart s).apply_symm_apply _).trans ((ret s z).trans right.symm)

theorem marked_crossing_chart_affine_event {K : AnalyticKnot} (E : OneHole.Event K)
    (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow,
      ∀ p q u, C.box E.b ((1-u) • p+u • q)=edge (C.box E.b p) (C.box E.b q) u :=
  marked_crossing_chart_affine_center E.toCrossingWindow F

theorem event_nontangent {K : AnalyticKnot} (E : OneHole.Event K) :
    ¬ endpointTangent K E.a E.b := by
  obtain ⟨i,hi,event⟩ := mem_iUnion₂.mp E.event
  have independent := E.D.transverse i hi E.b event
  rintro ⟨c,h⟩
  have impossible := independent.eq_of_smul_apply_eq_smul_apply
    1 c (2 : Fin 3) (0 : Fin 3) one_ne_zero (by simpa using! h)
  exact (by decide : (2 : Fin 3) ≠ 0) impossible

theorem exposed_event_affine_marked_chart {K : AnalyticKnot} (E : OneHole.Event K)
    (exposed : Exposed K E.a) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow,
      ∀ p q u, C.box E.b ((1-u) • p+u • q)=edge (C.box E.b p) (C.box E.b q) u := by
  have hb : E.b ∈ Ioo E.a (E.a+1) :=
    ⟨E.times.1.trans (E.times.2.1.trans E.times.2.2.1),
      E.times.2.2.2.1.trans (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)⟩
  obtain ⟨F⟩ := Slide.sourceFan_exists K E.anchor hb exposed
    (Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K E.anchor hb) (event_nontangent E))
  exact marked_crossing_chart_affine_event E F

namespace MarkedCrossingChart

theorem endCap_eq_physical_edge {K : AnalyticKnot} {E : OneHole.Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (affine : ∀ p q u, C.box E.b ((1-u) • p+u • q)=edge (C.box E.b p) (C.box E.b q) u)
    (e : Bool) (u : Time) :
    C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u : ℝ) := by
  have endpoints := C.endCap_endpoints.self_of_nhds e
  have barycentric :
      ((face e : ℝ),(u : ℂ)*crossingStrand (C.height E.b) (face e)) =
        (1-(u : ℝ)) • ((face e : ℝ),(0 : ℂ)) +
          (u : ℝ) • ((face e : ℝ),crossingStrand (C.height E.b) (face e)) := by
    apply Prod.ext
    · change (face e : ℝ) = (1-(u : ℝ))*(face e : ℝ)+(u : ℝ)*(face e : ℝ)
      ring
    · simp [Complex.real_smul]
  change C.box E.b _ = _
  rw [barycentric,affine]
  simpa [endCap] using! congrArg₂ (fun p q => edge p q (u : ℝ)) endpoints.1 endpoints.2

end MarkedCrossingChart

theorem exposed_event_straight_caps {K : AnalyticKnot} (E : OneHole.Event K)
    (exposed : Exposed K E.a) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow, ∀ (e : Bool) (u : Time),
      C.endCap E.b (MarkedCrossingChart.face e) u =
        edge (E.D.editedSource (C.sourceFoot E.b e))
          (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u : ℝ) := by
  obtain ⟨C,affine⟩ := exposed_event_affine_marked_chart E exposed
  exact ⟨C,C.endCap_eq_physical_edge affine⟩

end Trefoil.Tangle
