import TrexagonCompat
import Trefoil.PrescribedInsetPresentation
import Trefoil.InsetSphereReturn
import Trefoil.PhysicalBandSphereData

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology MarkedCrossingChart
open scoped Topology
noncomputable section

structure Span (B : Time × Time → Space) (W : Space ≃ₜ Space) (r : ℝ) where
  arc : C(Time,Time × Time)
  embedding : IsEmbedding arc
  start : (arc 0).2=0
  finish : (arc 1).2=1
  interior : ∀ t : Time, t≠0 → t≠1 → (arc t).2.val∈Ioo (0:ℝ) 1
  hit : ∀ p, W (B p)∈sphere 0 r ↔ p∈range arc

structure Reduction (S : Set Space) (B : Time × Time → Space) (A : Bool → CircleMap) (inside : Bool) where
  d : Time
  pos : 0<d
  small : d.val<1/2
  link : Bool → CircleMap
  standard : StandardBandSum S (B ∘ core d small) link inside
  restore : ∀ (W : Space ≃ₜ Space) (r : ℝ), (∀ e, range (link e)⊆side W r inside e) →
    ∃ V : Space ≃ₜ Space, (∀ e, range (A e)⊆side V r inside e) ∧
      (∀ p, V (B p)∈sphere 0 r ↔ ∃ q, core d small q=p ∧ W (B (core d small q))∈sphere 0 r) ∧
      ∀ q : Time × Time, 0<q.1 → q.1<1 → ∀ᶠ x in 𝓝 (B (core d small q)), V x=W x

section
variable {S : Set Space} {B : Time × Time → Space} {A : Bool → CircleMap} {X : Bool → Time → Space}
variable (F : Frame S B A X) (J : (ℝ × ℂ) ≃ₜ Space) (rect : ∀ p, J (coord p)=B p)
include F rect

theorem Frame.reduction_of_presentation (closed : IsClosed S)
    {d : Time} (hd : 0<d) {sm : d.val<1/2} {A' : Bool → CircleMap} {inside : Bool}
    (band : StandardBandSum S (B ∘ core d sm) A' inside)
    (parts : ∀ e, range (A' e)=range (X e) ∪ B '' {p | rim e d p}) :
    Nonempty (Reduction S B A inside) := by
  refine ⟨⟨d,hd,sm,A',band,?_⟩⟩
  intro W r sides
  let T := core d sm
  obtain ⟨H,_,fixed,wings,labels⟩ := F.restore_wings J rect closed d hd sm (side W r inside)
    (side_open W r inside) (fun e => (parts e) ▸ sides e)
  let V := H.trans W
  have same (q : Time × Time) : H (B (T q))=B (T q) := by
    rw [←rect (T q)]
    exact fixed _ (inset_bounds _ _ (ordered sm) q.1).1 (inset_bounds _ _ (ordered sm) q.1).2
  refine ⟨V,?_,?_,?_⟩
  · intro e x hx
    have mem := labels e hx
    unfold side at mem ⊢
    split_ifs at mem ⊢ <;> exact mem
  · intro p
    constructor
    · intro hit
      by_cases h : p∈range T
      · obtain ⟨q,rfl⟩ := h
        exact ⟨q,rfl,by change W (H (B (T q)))∈_ at hit; rwa [same] at hit⟩
      · have limits := mt (core_range d sm p).2 h
        have outer : ∃ e, wing e d p := by
          by_cases early : p.1≤d
          · exact ⟨true,early⟩
          · have late : far d<p.1 := lt_of_not_ge (fun r => limits ⟨le_of_not_ge early,r⟩)
            refine ⟨false,?_⟩
            change 1-p.1.val≤d.val
            change 1-d.val<p.1.val at late
            linarith
        obtain ⟨e,he⟩ := outer
        exact (side_misses (wings e p he) hit).elim
    · rintro ⟨q,rfl,h⟩
      change W (H (B (T q)))∈_
      rwa [same]
  · intro q l u
    have p0 : 0<q.1.val := l
    have p1 : q.1.val<1 := u
    have slope : 0<(far d).val-d.val := sub_pos.mpr (ordered sm)
    have lower : d.val<(T q).1.val := by
      change d.val<d.val+((far d).val-d.val)*q.1.val
      linarith [mul_pos slope p0]
    have upper : (T q).1.val<(far d).val := by
      change d.val+((far d).val-d.val)*q.1.val<(far d).val
      linarith [mul_lt_mul_of_pos_left p1 slope]
    let f (x : Space) := (J.symm x).1
    have cf : Continuous f := continuous_fst.comp J.symm.continuous
    have eq : f (B (T q))=(T q).1.val := by
      rw [←rect]; exact congrArg Prod.fst (J.symm_apply_apply _)
    have near : ∀ᶠ x in 𝓝 (B (T q)), f x∈Ioo d.val (far d).val :=
      cf.continuousAt (isOpen_Ioo.mem_nhds (eq ▸ ⟨lower,upper⟩))
    filter_upwards [near] with x hx
    have keep := fixed (J.symm x) hx.1.le hx.2.le
    rw [J.apply_symm_apply] at keep
    exact congrArg W keep
end

theorem Reduction.lift_span {S : Set Space} {B : Time × Time → Space} {A : Bool → CircleMap}
    {inside : Bool} (R : Reduction S B A inside) (W : Space ≃ₜ Space) (r : ℝ)
    (sides : ∀ e, range (R.link e)⊆side W r inside e)
    (P : Span (B ∘ core R.d R.small) W r) :
    ∃ (V : Space ≃ₜ Space) (Q : Span B V r), (∀ e, range (A e)⊆side V r inside e) ∧
      (∀ t, Q.arc t=core R.d R.small (P.arc t)) ∧
      ∀ᶠ x in 𝓝 (B (Q.arc 0)), V x=W x := by
  let T := core R.d R.small
  obtain ⟨V,old,hits,germ⟩ := R.restore W r sides
  let arc : C(Time,Time × Time) := ⟨T ∘ P.arc,(core_embedding R.d R.small).continuous.comp P.arc.continuous⟩
  have full (p : Time × Time) : V (B p)∈sphere 0 r ↔ p∈range arc := by
    rw [hits]
    constructor
    · rintro ⟨q,rfl,h⟩
      obtain ⟨t,rfl⟩ := (P.hit q).1 h
      exact ⟨t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨P.arc t,rfl,(P.hit _).2 (mem_range_self t)⟩
  let Q : Span B V r := ⟨arc,(core_embedding R.d R.small).comp P.embedding,P.start,P.finish,P.interior,full⟩
  let p := P.arc 0
  have root : W (B (T p))∈sphere 0 r := (P.hit p).2 (mem_range_self 0)
  have avoid (e : Bool) (h : p.1=face e) : False :=
    side_misses (sides e ((R.standard.short_sides e p).2 h)) root
  have lo : 0<p.1 := lt_of_le_of_ne p.1.property.1 (fun h => avoid true h.symm)
  have hi : p.1<1 := lt_of_le_of_ne p.1.property.2 (fun h => avoid false h)
  exact ⟨V,Q,old,fun _ => rfl,germ p lo hi⟩

end
end Trefoil.Tangle.BandTrim

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric Topology BandTrim
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

theorem prescribed_band_reduction :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ inside : Bool, IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s inside)) (range (C.smoothingCircle s (!inside))) →
      Nonempty (Reduction (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) inside) := by
  have win : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.L E.R := isOpen_Ioo.mem_nhds
    ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  filter_upwards [C.prescribed_inset_standard_sum,C.standard_band_away_from_corners,
    C.prescribed_band_frame,win.filter_mono nhdsWithin_le_nhds] with s result coords F insideTime
  intro inside unk split
  obtain ⟨d,sm,A',hd,pres,parts⟩ := result inside unk split
  obtain ⟨hk,_,_,rect,_⟩ := coords
  have compact : IsCompact (E.D.family s) := by
    rw [E.D.family_eq_editedSource (Ioo_subset_Icc_self insideTime)]
    exact (isCompact_Icc.image E.D.editedSource_continuous).union (isCompact_Icc.image (by unfold edge; fun_prop))
  exact F.reduction_of_presentation (C.continuedBandBox s hk) rect compact.isClosed hd pres parts

end
end Trefoil.Tangle.MarkedCrossingChart
