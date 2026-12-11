import TrexagonCompat
import MarkedChordFaces
import AlternateWallCircle

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Topology
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

private theorem blend_mem {a b : ℝ} (ab : a≤b) (t : Time) :
    blend a b t∈Icc a b ∧ blend b a t∈Icc a b := by
  dsimp [blend]
  have h := mul_nonneg t.property.1 (sub_nonneg.mpr ab)
  have k := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr ab)
  constructor <;> constructor <;> nlinarith

private theorem blend_range {a b : ℝ} (ab : a≤b) :
    range (blend a b)=Icc a b ∧ range (blend b a)=Icc a b := by
  have intermediate (x y : ℝ) : OrdConnected (range (blend x y)) :=
    (isPreconnected_range (show Continuous (blend x y) by unfold blend; fun_prop)).ordConnected
  have left (x y : ℝ) : x∈range (blend x y) := ⟨0,by simp [blend]⟩
  have right (x y : ℝ) : y∈range (blend x y) := ⟨1,by simp [blend]⟩
  constructor
  · exact Subset.antisymm (by rintro _ ⟨u,rfl⟩; exact (blend_mem ab u).1)
      ((intermediate a b).out (left a b) (right a b))
  · exact Subset.antisymm (by rintro _ ⟨u,rfl⟩; exact (blend_mem ab u).2)
      ((intermediate b a).out (right b a) (left b a))

private theorem blend_inj {a b : ℝ} (ab : a≠b) : Function.Injective (blend a b) := by
  intro u v h
  apply Subtype.ext
  have e : (u.val-v.val)*(b-a)=0 := by dsimp [blend] at h; linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ab.symm))

noncomputable def componentTrace (s : ℝ) (e : Bool) :=
  (E.D.editedSource '' C.sourceTail s e ∪ edge (K.curve E.a) (K.curve s) '' C.returnTail s e) ∪
    range (C.endCap s (face e))

theorem componentTraces_disjoint :
    ∀ᶠ s in 𝓝 E.b, Disjoint (C.componentTrace s false) (C.componentTrace s true) := by
  obtain ⟨aL,lp,pb,bq,qr,Ra⟩ := E.times
  filter_upwards [C.feet_order,C.endCap_incidence,C.exterior_incidence,
    isOpen_Ioo.mem_nhds (show E.b∈Ioo E.L E.R from ⟨lp.trans pb,bq.trans qr⟩)] with s ord caps ext hs
  have sl := ord.1 false
  have sr := ord.1 true
  have si := E.D.editedSource_injOn E.anchor Ra (Ioo_subset_Icc_self hs)
  have ri := chord_parameter_injective (Cap.distinct_anchor K E.anchor ⟨aL.trans hs.1,hs.2.trans Ra⟩).symm
  have ls {t} (h : t∈C.sourceTail s false) : t∈Icc E.a s := ⟨h.1,h.2.trans sl.1.2.le⟩
  have rs {t} (h : t∈C.sourceTail s true) : t∈Icc E.a s := ⟨sr.1.1.le.trans h.1,h.2⟩
  have lr {t} (h : t∈C.returnTail s false) : t∈Icc (0:ℝ) 1 := ⟨h.1,h.2.trans sl.2.2.le⟩
  have rr {t} (h : t∈C.returnTail s true) : t∈Icc (0:ℝ) 1 := ⟨sr.2.1.le.trans h.1,h.2⟩
  apply Set.disjoint_left.mpr
  rintro _ ((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,rfl⟩) ((⟨u,hu,h⟩|⟨u,hu,h⟩)|⟨u,h⟩)
  · have e := si (rs hu) (ls ht) h
    exact (not_le_of_gt ord.2.1) (hu.1.trans (e ▸ ht.2))
  · exact Bool.noConfusion (((ext false true t ht u hu).1 h.symm).1)
  · have e := ((caps true u).1 t (ls ht)).1 h.symm
    exact (not_le_of_gt ord.2.1) (e.1 ▸ ht.2)
  · exact Bool.noConfusion (((ext true false u hu t ht).1 h).1)
  · have e := ri h
    exact (not_le_of_gt ord.2.2) (hu.1.trans (e ▸ ht.2))
  · have e := ((caps true u).2 t (lr ht)).1 h.symm
    exact (not_le_of_gt ord.2.2) (e.1 ▸ ht.2)
  · have e := ((caps false t).1 u (rs hu)).1 h
    exact (not_le_of_gt ord.2.1) (e.1 ▸ hu.1)
  · have e := ((caps false t).2 u (rr hu)).1 h
    exact (not_le_of_gt ord.2.2) (e.1 ▸ hu.1)
  · exact Set.disjoint_left.mp (C.endCaps_disjoint s) ⟨t,rfl⟩ ⟨u,h⟩

noncomputable def smoothingCircle (s : ℝ) (e : Bool) : AddCircle (3:ℝ) → Space :=
  triangleCircle (C.smoothingLeg s e 0) (C.smoothingLeg s e 1) (C.smoothingLeg s e 2)

theorem smoothingCircles_trace :
    ∀ᶠ s in 𝓝 E.b, (∀ e, IsEmbedding (C.smoothingCircle s e) ∧ range (C.smoothingCircle s e)=C.componentTrace s e) ∧
      Disjoint (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) := by
  obtain ⟨aL,lp,pb,bq,qr,Ra⟩ := E.times
  filter_upwards [C.feet_order,C.endCap_incidence,C.exterior_incidence,C.smoothingLeg_continuous,
    C.smoothingLeg_glue,C.componentTraces_disjoint,isOpen_Ioo.mem_nhds
      (show E.b∈Ioo E.L E.R from ⟨lp.trans pb,bq.trans qr⟩)] with s ord caps ext cont glue disj hs
  have all (e : Bool) : IsEmbedding (C.smoothingCircle s e) ∧
      range (C.smoothingCircle s e) = C.componentTrace s e := by
    let T := blend (if e then s else E.a) (C.sourceFoot s e)
    let U := blend (C.returnFoot s e) (if e then 1 else 0)
    have Tin (x : Time) : T x∈C.sourceTail s e := by
      cases e
      · exact (blend_mem (ord.1 false).1.1.le x).1
      · exact (blend_mem (ord.1 true).1.2.le x).2
    have Uin (x : Time) : U x∈C.returnTail s e := by
      cases e
      · exact (blend_mem (ord.1 false).2.1.le x).2
      · exact (blend_mem (ord.1 true).2.2.le x).1
    have TI (x : Time) : T x∈Icc E.a s := by
      cases e
      · exact ⟨(Tin x).1,(Tin x).2.trans (ord.1 false).1.2.le⟩
      · exact ⟨(ord.1 true).1.1.le.trans (Tin x).1,(Tin x).2⟩
    have UI (x : Time) : U x∈Icc (0:ℝ) 1 := by
      cases e
      · exact ⟨(Uin x).1,(Uin x).2.trans (ord.1 false).2.2.le⟩
      · exact ⟨(ord.1 true).2.1.le.trans (Uin x).1,(Uin x).2⟩
    have Tinj : Function.Injective T := by
      apply blend_inj; cases e
      · exact (ord.1 false).1.1.ne
      · exact (ord.1 true).1.2.ne'
    have Uinj : Function.Injective U := by
      apply blend_inj; cases e
      · exact (ord.1 false).2.1.ne'
      · exact (ord.1 true).2.2.ne
    have cv (j : Fin 3) : Continuous (C.smoothingLeg s e j) := by
      apply continuous_iff_continuousAt.mpr; intro u
      exact (cont e j u).comp (continuousAt_const.prodMk continuousAt_id)
    have si := E.D.editedSource_injOn E.anchor Ra (Ioo_subset_Icc_self hs)
    have ri := chord_parameter_injective (Cap.distinct_anchor K E.anchor ⟨aL.trans hs.1,hs.2.trans Ra⟩).symm
    have H := triangle_circle (C.smoothingLeg s e 0) (C.smoothingLeg s e 1) (C.smoothingLeg s e 2)
      (cv 0) (cv 1) (cv 2) (fun x y h => Tinj (si (TI x) (TI y) h)) (C.endCap_injective s e)
      (fun x y h => Uinj (ri h)) (fun x y => ?_) (fun x y => ?_) (fun x y => ?_)
    · refine ⟨H.1,?_⟩
      change range (triangleCircle _ _ _)=_
      have ts : range T=C.sourceTail s e := by
        cases e
        · exact (blend_range (ord.1 false).1.1.le).1
        · exact (blend_range (ord.1 true).1.2.le).2
      have us : range U=C.returnTail s e := by
        cases e
        · exact (blend_range (ord.1 false).2.1.le).2
        · exact (blend_range (ord.1 true).2.2.le).1
      rw [H.2,componentTrace,←ts,←us,←range_comp,←range_comp]
      change ((_ : Set Space) ∪ _) ∪ _ = (_ ∪ _) ∪ _
      rw [union_assoc,union_assoc]; congr 1; exact union_comm _ _
    · constructor
      · intro h; obtain ⟨a,b⟩ := ((caps e y).1 (T x) (TI x)).1 h
        exact ⟨Tinj (a.trans (by simp [T,blend])),b⟩
      · rintro ⟨rfl,rfl⟩; exact glue e 0
    · constructor
      · intro h; obtain ⟨a,b⟩ := ((caps e x).2 (U y) (UI y)).1 h.symm
        exact ⟨b,Uinj (a.trans (by simp [U,blend]))⟩
      · rintro ⟨rfl,rfl⟩; exact glue e 1
    · constructor
      · intro h; obtain ⟨_,a,b⟩ := (ext e e (T y) (Tin y) (U x) (Uin x)).1 h.symm
        exact ⟨Uinj (b.trans (by simp [U,blend])),Tinj (a.trans (by simp [T,blend]))⟩
      · rintro ⟨rfl,rfl⟩; exact glue e 2
  exact ⟨all,(all false).2 ▸ (all true).2 ▸ disj⟩

theorem smoothingCircles_embed :
    ∀ᶠ s in 𝓝 E.b, (∀ e, IsEmbedding (C.smoothingCircle s e)) ∧
      Disjoint (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) :=
  C.smoothingCircles_trace.mono (fun _ h => ⟨fun e => (h.1 e).1,h.2⟩)

end
end Trefoil.Tangle.MarkedCrossingChart
