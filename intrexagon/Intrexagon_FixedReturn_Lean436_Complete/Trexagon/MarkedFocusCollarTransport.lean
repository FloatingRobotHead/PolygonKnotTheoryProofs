import TrexagonCompat
import MovingFocusCollaredSmoothing

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Topology
open scoped Topology
noncomputable section
local instance : Fact ((0:ℝ)≤1) := ⟨by norm_num⟩

private theorem blend_monotone {a b : ℝ} (ab : a≤b) : Monotone (blend a b) := by
  intro u v uv
  have h := mul_nonneg (sub_nonneg.mpr (show (u:ℝ)≤v from uv)) (sub_nonneg.mpr ab)
  dsimp [blend]
  nlinarith

private theorem blend_antitone {a b : ℝ} (ab : b≤a) : Antitone (blend a b) := by
  intro u v uv
  have h := mul_nonneg (sub_nonneg.mpr (show (u:ℝ)≤v from uv)) (sub_nonneg.mpr ab)
  dsimp [blend]
  nlinarith

private theorem blend_prefix (a b : ℝ) (u : Time) :
    blend a b '' Icc (0:Time) u = uIcc a (blend a b u) := by
  have conn : OrdConnected (blend a b '' Icc (0:Time) u) :=
    (isPreconnected_Icc.image (blend a b) (by unfold blend; fun_prop)).ordConnected
  have aa : a∈blend a b '' Icc (0:Time) u := ⟨0,⟨le_rfl,bot_le⟩,by simp [blend]⟩
  have bb : blend a b u∈blend a b '' Icc (0:Time) u := ⟨u,⟨bot_le,le_rfl⟩,rfl⟩
  rcases le_total a b with ab|ab
  · have mono := blend_monotone ab
    have au : a≤blend a b u := by simpa [blend] using! mono (show (0:Time)≤u from bot_le)
    rw [uIcc_of_le au]
    apply Subset.antisymm _ (conn.out aa bb)
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨by simpa [blend] using! mono hv.1,mono hv.2⟩
  · have anti := blend_antitone ab
    have ua : blend a b u≤a := by simpa [blend] using! anti (show (0:Time)≤u from bot_le)
    rw [uIcc_of_ge ua]
    apply Subset.antisymm _ (conn.out bb aa)
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨anti hv.2,by simpa [blend] using! anti hv.1⟩

private theorem blend_range (a b : ℝ) : range (blend a b)=uIcc a b := by
  have h := blend_prefix a b (1:Time)
  rw [←unitInterval.univ_eq_Icc] at h
  simpa [blend] using! h

private theorem blend_injective {a b : ℝ} (ab : a≠b) : Function.Injective (blend a b) := by
  intro u v h
  apply Subtype.ext
  have eq : (u.val-v.val)*(b-a)=0 := by
    dsimp [blend] at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ab.symm))

private theorem arc_reparametrization {X : Type*} [TopologicalSpace X]
    (f g : Time → X) (hf : IsEmbedding f) (hg : IsEmbedding g) (H : X ≃ₜ X)
    (image : H '' range f=range g) (foot : H (f 1)=g 1) :
    ∃ ρ : Time ≃ₜ Time, StrictMono ρ ∧ ρ 0=0 ∧ ρ 1=1 ∧
      ∀ u, g (ρ u)=H (f u) := by
  let F := hf.toHomeomorph
  let G := hg.toHomeomorph
  let ρ := F.trans ((H.image (range f)).trans ((Homeomorph.setCongr image).trans G.symm))
  have point (u : Time) : g (ρ u)=H (f u) := by
    have h := congrArg Subtype.val (G.apply_symm_apply
      ((Homeomorph.setCongr image) ((H.image (range f)) (F u))))
    exact h
  have one : ρ 1=1 := hg.injective ((point 1).trans foot)
  have mono : StrictMono ρ := by
    rcases ρ.continuous.strictMono_of_inj_boundedOrder' ρ.injective with m|m
    · exact m
    · have h := m (show (0:Time)<1 by norm_num)
      rw [one] at h
      exact (not_lt_of_ge (show ρ 0≤(1:Time) from le_top) h).elim
  have zero : ρ 0=0 := by
    apply le_antisymm _ bot_le
    have h := mono.monotone (show (0:Time)≤ρ.symm 0 from bot_le)
    simpa using! h
  exact ⟨ρ,mono,zero,one,point⟩

private theorem interval_reparametrization_prefix (ρ : Time ≃ₜ Time) (mono : StrictMono ρ)
    (u : Time) :
    ρ '' Icc (0:Time) u=Icc (0:Time) (ρ u) := by
  apply Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨bot_le,mono.monotone hv.2⟩
  · intro v hv
    refine ⟨ρ.symm v,⟨bot_le,?_⟩,ρ.apply_symm_apply v⟩
    exact mono.le_iff_le.mp (by simpa using! hv.2)

theorem embedded_interval_outer_mark {X : Type*} [TopologicalSpace X] [T2Space X]
    (f g : ℝ → X) (cf : Continuous f) (cg : Continuous g)
    {a b c d : ℝ} (ab : a≠b) (cd : c≠d)
    (if' : InjOn f (uIcc a b)) (ig : InjOn g (uIcc c d))
    (H : X ≃ₜ X) (total : H '' (f '' uIcc a b)=g '' uIcc c d)
    (foot : H (f b)=g d) {m : ℝ} (hm : m∈uIcc a b) :
    ∃ n∈uIcc c d, H (f m)=g n ∧ H '' (f '' uIcc a m)=g '' uIcc c n := by
  let F := f ∘ blend a b
  let G := g ∘ blend c d
  have fr : range F=f '' uIcc a b := by
    change range (f ∘ blend a b)=_
    rw [range_comp,blend_range]
  have gr : range G=g '' uIcc c d := by
    change range (g ∘ blend c d)=_
    rw [range_comp,blend_range]
  have finj : Function.Injective F := by
    intro u v h
    apply blend_injective ab
    exact if' (blend_range a b ▸ mem_range_self u)
      (blend_range a b ▸ mem_range_self v) h
  have ginj : Function.Injective G := by
    intro u v h
    apply blend_injective cd
    exact ig (blend_range c d ▸ mem_range_self u)
      (blend_range c d ▸ mem_range_self v) h
  have fc : Continuous F := cf.comp (by unfold blend; fun_prop)
  have gc : Continuous G := cg.comp (by unfold blend; fun_prop)
  have fe : IsEmbedding F := (fc.isClosedEmbedding finj).isEmbedding
  have ge : IsEmbedding G := (gc.isClosedEmbedding ginj).isEmbedding
  obtain ⟨ρ,mono,zero,_,point⟩ := arc_reparametrization F G fe ge H
    (by rwa [fr,gr]) (by simpa [F,G,blend] using! foot)
  obtain ⟨u,hu⟩ := (blend_range a b).symm ▸ hm
  let n := blend c d (ρ u)
  have hn : n∈uIcc c d := blend_range c d ▸ mem_range_self (ρ u)
  refine ⟨n,hn,?_,?_⟩
  · rw [←hu]
    exact (point u).symm
  · rw [←hu,←blend_prefix a b u,←blend_prefix c d (ρ u)]
    simp only [image_image]
    change (H ∘ F) '' Icc (0:Time) u=G '' Icc (0:Time) (ρ u)
    have eq : H ∘ F=G ∘ ρ := funext (fun v => (point v).symm)
    rw [eq,image_comp,interval_reparametrization_prefix ρ mono]

variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

private theorem source_tail_interval {s : ℝ} (e : Bool)
    (h : C.sourceFoot s e∈Ioo E.a s) :
    uIcc (if e then s else E.a) (C.sourceFoot s e)=C.sourceTail s e := by
  cases e
  · exact uIcc_of_le h.1.le
  · exact uIcc_of_ge h.2.le

private theorem return_tail_interval {s : ℝ} (e : Bool)
    (h : C.returnFoot s e∈Ioo (0:ℝ) 1) :
    uIcc (if e then (1:ℝ) else 0) (C.returnFoot s e)=C.returnTail s e := by
  cases e
  · exact uIcc_of_le h.1.le
  · exact uIcc_of_ge h.2.le

private theorem source_outer_interval {s m : ℝ} (e : Bool) (h : m∈C.sourceTail s e) :
    uIcc (if e then s else E.a) m=(if e then Icc m s else Icc E.a m) := by
  cases e
  · exact uIcc_of_le h.1
  · exact uIcc_of_ge h.2

private theorem return_outer_interval {s m : ℝ} (e : Bool) (h : m∈C.returnTail s e) :
    uIcc (if e then (1:ℝ) else 0) m=(if e then Icc m 1 else Icc 0 m) := by
  cases e
  · exact uIcc_of_le h.1
  · exact uIcc_of_ge h.2

private theorem source_tail_subset {s : ℝ} (e : Bool)
    (h : C.sourceFoot s e∈Ioo E.a s) : C.sourceTail s e⊆Icc E.a s := by
  intro u hu
  cases e
  · exact ⟨hu.1,hu.2.trans h.2.le⟩
  · exact ⟨h.1.le.trans hu.1,hu.2⟩

theorem collar_marks_of_labeled_blocks {s t : ℝ}
    (hs : s∈Icc E.L E.R) (ht : t∈Icc E.L E.R)
    (ordS : ∀ e, C.sourceFoot s e∈Ioo E.a s ∧ C.returnFoot s e∈Ioo (0:ℝ) 1)
    (ordT : ∀ e, C.sourceFoot t e∈Ioo E.a t ∧ C.returnFoot t e∈Ioo (0:ℝ) 1)
    (H : Space ≃ₜ Space)
    (sourceImages : ∀ e, H '' C.sourceBlock s e=C.sourceBlock t e)
    (returnImages : ∀ e, H '' C.returnBlock s e=C.returnBlock t e)
    (feet : ∀ e,
      H (E.D.editedSource (C.sourceFoot s e))=E.D.editedSource (C.sourceFoot t e) ∧
      H (edge (K.curve E.a) (K.curve s) (C.returnFoot s e))=
        edge (K.curve E.a) (K.curve t) (C.returnFoot t e))
    (M : C.CollarMarks s) :
    ∃ N : C.CollarMarks t,
      (∀ e, H '' (E.D.editedSource '' M.sourceOutside e)=
        E.D.editedSource '' N.sourceOutside e) ∧
      (∀ e, H '' (edge (K.curve E.a) (K.curve s) '' M.returnOutside e)=
        edge (K.curve E.a) (K.curve t) '' N.returnOutside e) ∧
      (∀ e, H '' M.exterior e=N.exterior e) ∧
      (∀ e, H (E.D.editedSource (M.source e))=E.D.editedSource (N.source e) ∧
        H (edge (K.curve E.a) (K.curve s) (M.returning e))=
          edge (K.curve E.a) (K.curve t) (N.returning e)) := by
  obtain ⟨aL,_,_,_,_,Ra⟩ := E.times
  have sourceChoice (e : Bool) :
      ∃ n∈C.sourceTail t e, H (E.D.editedSource (M.source e))=E.D.editedSource n ∧
        H '' (E.D.editedSource '' M.sourceOutside e)=
          E.D.editedSource '' (if e then Icc n t else Icc E.a n) := by
    have first : (if e then s else E.a)≠C.sourceFoot s e := by
      cases e
      · exact (ordS false).1.1.ne
      · exact (ordS true).1.2.ne'
    have last : (if e then t else E.a)≠C.sourceFoot t e := by
      cases e
      · exact (ordT false).1.1.ne
      · exact (ordT true).1.2.ne'
    have intS := C.source_tail_interval e (ordS e).1
    have intT := C.source_tail_interval e (ordT e).1
    have injS : InjOn E.D.editedSource (uIcc (if e then s else E.a) (C.sourceFoot s e)) := by
      rw [intS]
      exact (E.D.editedSource_injOn E.anchor Ra hs).mono (C.source_tail_subset e (ordS e).1)
    have injT : InjOn E.D.editedSource (uIcc (if e then t else E.a) (C.sourceFoot t e)) := by
      rw [intT]
      exact (E.D.editedSource_injOn E.anchor Ra ht).mono (C.source_tail_subset e (ordT e).1)
    obtain ⟨n,hn,point,image⟩ := embedded_interval_outer_mark E.D.editedSource E.D.editedSource
      E.D.editedSource_continuous E.D.editedSource_continuous first last injS injT H
      (by simpa only [intS,intT,sourceBlock] using! sourceImages e) (feet e).1
      (by simpa only [intS] using! M.source_mem e)
    have mem : n∈C.sourceTail t e := intT ▸ hn
    refine ⟨n,mem,point,?_⟩
    simpa only [C.source_outer_interval e (M.source_mem e),C.source_outer_interval e mem,
      CollarMarks.sourceOutside] using image
  have returnChoice (e : Bool) :
      ∃ n∈C.returnTail t e,
        H (edge (K.curve E.a) (K.curve s) (M.returning e))=edge (K.curve E.a) (K.curve t) n ∧
        H '' (edge (K.curve E.a) (K.curve s) '' M.returnOutside e)=
          edge (K.curve E.a) (K.curve t) '' (if e then Icc n 1 else Icc 0 n) := by
    have first : (if e then (1:ℝ) else 0)≠C.returnFoot s e := by
      cases e
      · exact (ordS false).2.1.ne
      · exact (ordS true).2.2.ne'
    have last : (if e then (1:ℝ) else 0)≠C.returnFoot t e := by
      cases e
      · exact (ordT false).2.1.ne
      · exact (ordT true).2.2.ne'
    have intS := C.return_tail_interval e (ordS e).2
    have intT := C.return_tail_interval e (ordT e).2
    have injS := chord_parameter_injective
      (Cap.distinct_anchor K E.anchor ⟨aL.trans_le hs.1,hs.2.trans_lt Ra⟩).symm
    have injT := chord_parameter_injective
      (Cap.distinct_anchor K E.anchor ⟨aL.trans_le ht.1,ht.2.trans_lt Ra⟩).symm
    obtain ⟨n,hn,point,image⟩ := embedded_interval_outer_mark
      (edge (K.curve E.a) (K.curve s)) (edge (K.curve E.a) (K.curve t))
      (by unfold edge; fun_prop) (by unfold edge; fun_prop) first last injS.injOn injT.injOn H
      (by simpa only [intS,intT,returnBlock] using! returnImages e) (feet e).2
      (by simpa only [intS] using! M.return_mem e)
    have mem : n∈C.returnTail t e := intT ▸ hn
    refine ⟨n,mem,point,?_⟩
    simpa only [C.return_outer_interval e (M.return_mem e),C.return_outer_interval e mem,
      CollarMarks.returnOutside] using image
  choose source source_mem source_point source_image using sourceChoice
  choose returning return_mem return_point return_image using returnChoice
  let N : C.CollarMarks t := ⟨source,returning,source_mem,return_mem⟩
  refine ⟨N,source_image,return_image,?_,fun e => ⟨source_point e,return_point e⟩⟩
  intro e
  simp only [CollarMarks.exterior,image_union,source_image e,return_image e]
  rfl

theorem labeled_collared_exterior :
    ∀ᶠ s in 𝓝 E.b, ∀ᶠ t in 𝓝 E.b,
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun v : Time × Space => H v.1 v.2) ∧
        Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ u x, x∈spectatorEdges E.D C.i → H u x=x) ∧
        ∀ M : C.CollarMarks s, ∃ N : C.CollarMarks t,
          (∀ e, H 1 '' (E.D.editedSource '' M.sourceOutside e)=
            E.D.editedSource '' N.sourceOutside e) ∧
          (∀ e, H 1 '' (edge (K.curve E.a) (K.curve s) '' M.returnOutside e)=
            edge (K.curve E.a) (K.curve t) '' N.returnOutside e) ∧
          (∀ e, H 1 '' M.exterior e=N.exterior e) ∧
          (∀ e, H 1 (E.D.editedSource (M.source e))=E.D.editedSource (N.source e) ∧
            H 1 (edge (K.curve E.a) (K.curve s) (M.returning e))=
              edge (K.curve E.a) (K.curve t) (N.returning e)) := by
  obtain ⟨_,lp,pb,bq,qr,_⟩ := E.times
  have near : ∀ᶠ s in 𝓝 E.b, s∈Icc E.L E.R := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show E.b∈Ioo E.L E.R from ⟨lp.trans pb,bq.trans qr⟩)] with s hs
    exact Ioo_subset_Icc_self hs
  filter_upwards [C.labeled_smoothing_exterior,C.feet_order,near] with s ext ordS hs
  filter_upwards [ext,C.feet_order,near] with t data ordT ht
  obtain ⟨H,cf,ci,start,fixed,sourceImages,returnImages,_,feet⟩ := data
  refine ⟨H,cf,ci,start,fixed,?_⟩
  intro M
  exact C.collar_marks_of_labeled_blocks hs ht ordS.1 ordT.1
    (H 1) sourceImages returnImages feet M

end
end Trefoil.Tangle.MarkedCrossingChart
