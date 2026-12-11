import TrexagonCompat
import TransferInterface

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open scoped Topology OnePoint
noncomputable section

noncomputable def finitePoint (pole : AmbientThreeSphere) (x : Space) : AmbientThreeSphere :=
  compactificationToSphere pole (x : OnePoint Space)

theorem finitePoint_openEmbedding (pole : AmbientThreeSphere) :
    IsOpenEmbedding (finitePoint pole) :=
  (compactificationToSphere pole).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

theorem finitePoint_range (pole : AmbientThreeSphere) : range (finitePoint pole) = {pole}ᶜ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩ eq
    exact OnePoint.coe_ne_infty y ((compactificationToSphere pole).injective eq)
  · intro hx
    have h : (compactificationToSphere pole).symm x ≠ ∞ := by
      intro eq
      exact hx ((compactificationToSphere pole).symm_apply_eq.mp eq)
    obtain ⟨y,hy⟩ := OnePoint.ne_infty_iff_exists.mp h
    exact ⟨y,((compactificationToSphere pole).apply_eq_iff_eq_symm_apply).2 hy⟩

theorem descend_at_pole (pole : AmbientThreeSphere) (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere)
    (fixes : H pole = pole) :
    ∃ W : Space ≃ₜ Space, ∀ x, finitePoint pole (W x) = H (finitePoint pole x) := by
  let j := finitePoint pole
  have emb : IsOpenEmbedding j := finitePoint_openEmbedding pole
  have maps {F : AmbientThreeSphere ≃ₜ AmbientThreeSphere} (hf : F pole = pole) :
      ∀ x, F (j x) ∈ range j := by
    intro x
    rw [show range j = {pole}ᶜ from finitePoint_range pole]
    intro eq
    have same : j x = pole := F.injective (eq.trans hf.symm)
    exact OnePoint.coe_ne_infty x ((compactificationToSphere pole).injective same)
  choose f forward using maps fixes
  have backFix : H.symm pole = pole := (H.symm_apply_eq).2 fixes.symm
  choose g backward using maps backFix
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := fun x => emb.injective (by rw [backward,forward,H.symm_apply_apply])
    right_inv := fun x => emb.injective (by rw [forward,backward,H.apply_symm_apply])
    continuous_toFun := emb.isInducing.continuous_iff.2 (by
      simpa only [Function.comp_def,forward] using! H.continuous.comp emb.continuous)
    continuous_invFun := emb.isInducing.continuous_iff.2 (by
      simpa only [Function.comp_def,backward] using! H.symm.continuous.comp emb.continuous)
  },forward⟩

noncomputable def ProperArcIntersection {X : Type*} [TopologicalSpace X]
    (B : Time × Time → X) (surface : Set X) : Prop :=
  ∃ a : C(Time,X), IsEmbedding a ∧ range a = surface ∩ range B ∧
    ∀ t : Time, t ≠ 0 → t ≠ 1 → a t ∉ B '' {p | p.2=0 ∨ p.2=1}

theorem span_of_spatial_arc {X : Type*} [TopologicalSpace X]
    {b : Time × Time → X} (eb : IsEmbedding b) {surface : Set X}
    {B : Time × Time → Space} {W : Space ≃ₜ Space} {r : ℝ}
    (level : ∀ p, b p ∈ surface ↔ W (B p) ∈ sphere 0 r)
    (geom : ProperArcIntersection b surface)
    (cross : ∀ u : Time, ∃ x : Time, W (B (x,u)) ∈ sphere 0 r) :
    Nonempty (Span B W r) := by
  obtain ⟨a,ea,trace,proper⟩ := geom
  let inBand (t : Time) : range b := ⟨a t,(trace.le (mem_range_self t)).2⟩
  have cin : Continuous inBand := a.continuous.subtype_mk _
  let lift : C(Time,Time × Time) :=
    ⟨fun t => eb.toHomeomorph.symm (inBand t),eb.toHomeomorph.symm.continuous.comp cin⟩
  have lifted (t : Time) : b (lift t) = a t := by
    exact congrArg Subtype.val (eb.toHomeomorph.apply_symm_apply (inBand t))
  have elift : IsEmbedding lift := (lift.continuous.isClosedEmbedding (fun s t h =>
    ea.injective ((lifted s).symm.trans ((congrArg b h).trans (lifted t))))).isEmbedding
  have hit (p : Time × Time) : W (B p) ∈ sphere 0 r ↔ p ∈ range lift := by
    rw [←level p]
    constructor
    · intro hp
      obtain ⟨t,ht⟩ := trace.ge ⟨hp,mem_range_self p⟩
      exact ⟨t,eb.injective ((lifted t).trans ht)⟩
    · rintro ⟨t,rfl⟩
      rw [lifted]
      exact (trace.le (mem_range_self t)).1
  have inner (t : Time) (h0 : t≠0) (h1 : t≠1) :
      (lift t).2.val ∈ Ioo (0:ℝ) 1 := by
    have avoid (he : (lift t).2=0 ∨ (lift t).2=1) : False :=
      proper t h0 h1 ⟨lift t,he,lifted t⟩
    exact ⟨lt_of_le_of_ne (lift t).2.property.1 (fun h => avoid (.inl (Subtype.ext h.symm))),
      lt_of_le_of_ne (lift t).2.property.2 (fun h => avoid (.inr (Subtype.ext h)))⟩
  have endAt (u : Time) (hu : u=0 ∨ u=1) : ∃ t : Time, (t=0 ∨ t=1) ∧ (lift t).2=u := by
    obtain ⟨x,hx⟩ := cross u
    obtain ⟨t,ht⟩ := (hit _).1 hx
    have h := congrArg Prod.snd ht
    change (lift t).2=u at h
    refine ⟨t,?_,h⟩
    by_contra! interior
    exact proper t interior.1 interior.2
      ⟨lift t,hu.imp (fun e => h.trans e) (fun e => h.trans e),lifted t⟩
  obtain ⟨s,hs,lo⟩ := endAt 0 (.inl rfl)
  obtain ⟨t,ht,hi⟩ := endAt 1 (.inr rfl)
  have ne : s≠t := by rintro rfl; exact zero_ne_one (lo.symm.trans hi)
  rcases hs with hs|hs
  · have ht := ht.resolve_left (fun eq => ne (hs.trans eq.symm))
    exact ⟨⟨lift,elift,hs ▸ lo,ht ▸ hi,inner,hit⟩⟩
  · have ht := ht.resolve_right (fun eq => ne (hs.trans eq.symm))
    let R := unitInterval.symmHomeomorph
    let rev := lift.comp (⟨R,R.continuous⟩ : C(Time,Time))
    have r0 : R 0 = 1 := unitInterval.symm_zero
    have r1 : R 1 = 0 := unitInterval.symm_one
    refine ⟨⟨rev,elift.comp R.isEmbedding,?_,?_,?_,?_⟩⟩
    · change (lift (R 0)).2=0
      rwa [r0,←hs]
    · change (lift (R 1)).2=1
      rwa [r1,←ht]
    · intro v v0 v1
      exact inner _ (fun h => v1 (R.injective (h.trans r1.symm)))
        (fun h => v0 (R.injective (h.trans r0.symm)))
    · intro p
      rw [hit]
      exact ⟨fun ⟨t,ht⟩ => ⟨R.symm t,by change lift (R (R.symm t))=p; rwa [R.apply_symm_apply]⟩,
        fun ⟨t,ht⟩ => ⟨R t,ht⟩⟩

theorem hit_each_width {B : Time × Time → Space} {S : Set Space} {A : Bool → CircleMap}
    {inside : Bool} (standard : StandardBandSum S B A inside)
    {W : Space ≃ₜ Space} {r : ℝ} (sides : ∀ e, range (A e) ⊆ side W r inside e) :
    ∀ u : Time, ∃ x : Time, W (B (x,u)) ∈ sphere 0 r := by
  intro u
  let f (x : Time) := ‖W (B (x,u))‖
  have cf : Continuous f := (W.continuous.comp
    (standard.band_embedded.continuous.comp (continuous_id.prodMk continuous_const))).norm
  have cap (e : Bool) := sides e ((standard.short_sides e (MarkedCrossingChart.face e,u)).2 rfl)
  have lo : f (MarkedCrossingChart.face inside) < r :=
    mem_ball_zero_iff.mp (by simpa only [side,if_true,mem_preimage] using! cap inside)
  have ne : (!inside) ≠ inside := by cases inside <;> decide
  have hi : r < f (MarkedCrossingChart.face (!inside)) := by
    have out := cap (!inside)
    simpa only [side,if_neg ne,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le] using! out
  obtain ⟨x,hx⟩ := intermediate_value_univ _ _ cf ⟨lo.le,hi.le⟩
  exact ⟨x,mem_sphere_zero_iff_norm.2 hx⟩

end
end TrexagonTransfer
