import TrexagonCompat
import MarkedChordSmoothingMovie

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

noncomputable def sourceFoot (s : ℝ) (side : Bool) := C.cutTime (C.fixedMark s (face side))
noncomputable def returnFoot (s : ℝ) (side : Bool) := C.movingMark s (face side)
noncomputable def sourceTail (s : ℝ) (side : Bool) :=
  if side then Icc (C.sourceFoot s true) s else Icc E.a (C.sourceFoot s false)
noncomputable def returnTail (s : ℝ) (side : Bool) :=
  if side then Icc (C.returnFoot s true) 1 else Icc 0 (C.returnFoot s false)

theorem feet_order :
    ∀ᶠ s in 𝓝 E.b,
      (∀ e, C.sourceFoot s e∈Ioo E.a s ∧ C.returnFoot s e∈Ioo (0:ℝ) 1) ∧
      C.sourceFoot s false<C.sourceFoot s true ∧ C.returnFoot s false<C.returnFoot s true := by
  obtain ⟨_,lp,pb,_,_,_⟩ := E.times
  have pos : ∀ᶠ s in 𝓝 E.b, 0<C.scale s := C.scale.continuous.continuousAt.eventually
    (isOpen_Ioi.mem_nhds (show C.scale E.b∈Ioi 0 by rw [C.atEvent.2.2]; norm_num))
  filter_upwards [C.marks,eventually_gt_nhds (lp.trans pb),pos] with s marks hs gs
  refine ⟨fun e => ⟨C.cutTime_inside hs.le (Ioo_subset_Icc_self (marks (face e)).1),(marks (face e)).2.1⟩,?_,?_⟩
  · apply C.cutTime_strict; norm_num [fixedMark,face]; linarith [C.positive]
  · apply div_lt_div_of_pos_right _ gs; norm_num [face]; linarith [C.positive]

theorem endCap_incidence :
    ∀ᶠ s in 𝓝 E.b, ∀ e : Bool, ∀ u : Time,
      (∀ t∈Icc E.a s, E.D.editedSource t=C.endCap s (face e) u ↔ t=C.sourceFoot s e ∧ u=0) ∧
      (∀ v∈Icc (0:ℝ) 1, edge (K.curve E.a) (K.curve s) v=C.endCap s (face e) u ↔ v=C.returnFoot s e ∧ u=1) := by
  obtain ⟨aL,lp,pb,bq,qr,Ra⟩ := E.times
  filter_upwards [C.marks,C.feet_order,C.source_return_incidence_through_event,C.endCap_meets_family,
    isOpen_Ioo.mem_nhds (show E.b∈Ioo E.L E.R from ⟨lp.trans pb,bq.trans qr⟩)] with s marks bounds meet trace hs
  intro e u
  have m := marks (face e)
  have left : C.endCap s (face e) 0=E.D.editedSource (C.sourceFoot s e) := by
    simpa [endCap,sourceFoot,fixedMark] using!
      m.2.2.1.trans (C.cutTime_point (Ioo_subset_Icc_self m.1)).symm
  have right : C.endCap s (face e) 1=edge (K.curve E.a) (K.curve s) (C.returnFoot s e) := by
    simpa [endCap,returnFoot,movingMark] using! m.2.2.2
  have past := Ioo_subset_Icc_self hs
  have inj := E.D.editedSource_injOn E.anchor Ra past
  have inj' := chord_parameter_injective (Cap.distinct_anchor K E.anchor ⟨aL.trans hs.1,hs.2.trans Ra⟩).symm
  have outsideS : C.sourceFoot s e ∉ Ioo (C.cutTime (C.fixedMark s 1)) (C.cutTime (C.fixedMark s 0)) := by
    cases e <;> simp [sourceFoot,face]
  have outsideR : C.returnFoot s e ∉ Ioo (C.movingMark s 1) (C.movingMark s 0) := by
    cases e <;> simp [returnFoot,face]
  constructor
  · intro t ht; constructor
    · intro eq
      have here : C.endCap s (face e) u ∈ E.D.family s := by
        rw [←eq,E.D.family_eq_editedSource past]; exact Or.inl ⟨t,ht,rfl⟩
      rcases (trace e u).mp here with rfl|one
      · exact ⟨inj ht (Ioo_subset_Icc_self (bounds.1 e).1) (eq.trans left),rfl⟩
      · rw [one,right] at eq
        rcases meet t ht _ (Ioo_subset_Icc_self (bounds.1 e).2) eq with h|h|h
        · exact ((bounds.1 e).2.1.ne' h.2).elim
        · exact ((bounds.1 e).2.2.ne h.2).elim
        · exact (outsideR h.2.2).elim
    · rintro ⟨rfl,rfl⟩; exact left.symm
  · intro v hv; constructor
    · intro eq
      have here : C.endCap s (face e) u ∈ E.D.family s := by
        rw [←eq,E.D.family_eq_editedSource past]
        exact Or.inr ⟨1-v,⟨by linarith [hv.2],by linarith [hv.1]⟩,by unfold edge; module⟩
      rcases (trace e u).mp here with zero|rfl
      · rw [zero,left] at eq
        rcases meet _ (Ioo_subset_Icc_self (bounds.1 e).1) v hv eq.symm with h|h|h
        · exact ((bounds.1 e).1.1.ne' h.1).elim
        · exact ((bounds.1 e).1.2.ne h.1).elim
        · exact (outsideS h.2.1).elim
      · exact ⟨inj' (eq.trans right),rfl⟩
    · rintro ⟨rfl,rfl⟩; exact right.symm

theorem exterior_incidence :
    ∀ᶠ s in 𝓝 E.b, ∀ i j : Bool, ∀ t∈C.sourceTail s i, ∀ u∈C.returnTail s j,
      E.D.editedSource t=edge (K.curve E.a) (K.curve s) u ↔
        i=j ∧ t=(if i then s else E.a) ∧ u=(if i then 1 else 0) := by
  obtain ⟨aL,lp,pb,bq,qr,Ra⟩ := E.times
  filter_upwards [C.feet_order,C.source_return_incidence_through_event,
    isOpen_Ioo.mem_nhds (show E.b∈Ioo E.L E.R from ⟨lp.trans pb,bq.trans qr⟩)] with s h meet hs
  intro i j t ht u hu
  have l := h.1 false
  have r := h.1 true
  have sm := h.2.1
  have rm := h.2.2
  have ts : t∈Icc E.a s := by
    cases i
    · exact ⟨ht.1,ht.2.trans l.1.2.le⟩
    · exact ⟨r.1.1.le.trans ht.1,ht.2⟩
  have us : u∈Icc (0:ℝ) 1 := by
    cases j
    · exact ⟨hu.1,hu.2.trans l.2.2.le⟩
    · exact ⟨r.2.1.le.trans hu.1,hu.2⟩
  constructor
  · intro eq
    rcases meet t ts u us eq with h|h|h
    · obtain ⟨rfl,rfl⟩ := h
      cases i <;> cases j <;> simp [sourceTail,returnTail] at ht hu ⊢ <;> first | linarith [r.1.1,r.2.1] | trivial
    · obtain ⟨rfl,rfl⟩ := h
      cases i <;> cases j <;> simp [sourceTail,returnTail] at ht hu ⊢ <;> first | linarith [l.1.2,l.2.2] | trivial
    · have middle : t∈Ioo (C.sourceFoot s false) (C.sourceFoot s true) := h.2.1
      cases i
      · exact ((not_le_of_gt middle.1) ht.2).elim
      · exact ((not_le_of_gt middle.2) ht.1).elim
  · rintro ⟨rfl,rfl,rfl⟩
    have ends := E.D.editedSource_endpoints (Ioo_subset_Icc_self hs)
    cases i <;> simp [edge,ends]

end
end Trefoil.Tangle.MarkedCrossingChart
