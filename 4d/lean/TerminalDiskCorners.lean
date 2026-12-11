import ReclockedExteriorCorners
import MatchedTerminalIntervals
import CornerRelabeling
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set Topology GPVPositionedWord GPVPositionedWord.Weight GPVPositionedWord.BackwardSplit
open BackwardValue Progress.ExteriorLayers
noncomputable section
variable {W U : GPVPositionedWord} {sg uv : ℕ → Bool}

private def activeChord (i : W.chordLabels) : W.ActiveLabel := ⟨i.val,Finset.mem_union_right _ i.property⟩

private theorem visit_order (D : Drawing W sg) (ow : W.Ordered) (i : W.ActiveLabel) :
    D.shadow.visit (D.labels i,false) < D.shadow.visit (D.labels i,true) :=
  (D.shows.order i i false true).mp (ow.2.2 i.val (Finset.mem_union.mp i.property))

private theorem arrow_bit (D : Drawing W sg) (ow : W.Ordered) (term : W.Terminal)
    (i : W.ActiveLabel) (ha : i.val ∈ W.arrows) (p : ℕ → Bool) :
    bits W sg D.shadow D.labels p (D.labels i) = true := by
  have fwd : W.forward i.val = true := by
    cases h : W.forward i.val with
    | false => exact False.elim (term _ (Or.inl ⟨i.val,ha,h,rfl⟩))
    | true => rfl
  simp only [bits,heightBits,rawBit,visit_order D ow,ite_true,resolvedBy,mixed,D.labels.symm_apply_apply,ha,
    Option.map_some,GaussMark.resolve,fwd]
  rfl

private theorem chord_bit (D : Drawing W sg) (ow : W.Ordered) (i : W.chordLabels) (p : ℕ → Bool) :
    bits W sg D.shadow D.labels p (D.labels (activeChord i)) = (sg i.val == p i.val) := by
  have notA : i.val ∉ W.arrows := fun a => ow.separate a i.property
  simp only [bits,heightBits,rawBit,visit_order D ow,ite_true,resolvedBy,mixed,D.labels.symm_apply_apply,
     activeChord,notA,ite_false,Option.map_some,GaussMark.resolve]
  cases sg i.val <;> cases p i.val <;> rfl

private theorem avoid {D : Drawing W sg} {L : DescendingOutsideIntervals (Option W.chordLabels)}
    (subset : ∀ j, Icc (L.left j) (L.right j) ⊆ D.exitGap j) :
    Disjoint (D.chordTimes : Set ℝ) L.outside := by
  apply Set.disjoint_left.mpr
  rintro t hc ho
  obtain ⟨k,v,rfl⟩ := D.mem_chordTimes.mp hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp ho
  have hh := subset i hi
  exact hh.1.not_ge (D.before_prev hh.2)

private theorem coverage (D : Drawing W sg) {V : Set ℝ} {L : DescendingOutsideIntervals (Option W.chordLabels)}
    (atArr : ∀ j : W.ActiveLabel, j.val ∈ W.arrows → ∀ b, D.shadow.visit (D.labels j,b) ∈ L.outside)
    (atChord : ∀ j : W.chordLabels, ∀ b, chordVisit D j b ∈ V) :
    ∀ i, D.shadow.visit i ∈ V ∪ L.outside := by
  rintro ⟨j,b⟩
  let i := D.labels.symm j
  have eq : D.labels i=j := D.labels.apply_symm_apply j
  rw [←eq]
  rcases Finset.mem_union.mp i.property with a|k
  · exact Or.inr (atArr i a b)
  · exact Or.inl (atChord ⟨i.val,k⟩ b)

private def seedHeight (D : Drawing W sg) (p : ℕ → Bool) : ℝ → ℝ :=
  OneHole.periodicVisitHeight D.shadow.visit (OneHole.PeriodicShadow.values (bits W sg D.shadow D.labels p))

private theorem seedFits (D : Drawing W sg) (p : ℕ → Bool) : fits D.shadow
    (bits W sg D.shadow D.labels p) (seedHeight D p) := by
  intro j
  simp only [seedHeight,OneHole.periodicVisitHeight_at _ _ D.shadow.inPeriod D.shadow.distinct]
  cases h : bits W sg D.shadow D.labels p j <;> norm_num [OneHole.PeriodicShadow.values,h]

/-- For matched terminal words, all knot comparisons for all resolution corners
follow from the common disk for the stationary core and the corresponding
connector intervals. The marked height signs are constructed from the words. -/
theorem compare_terminal_after_motion (D : Drawing W sg) (E : Drawing U uv)
    (ow : W.Ordered) (ou : U.Ordered) (tw : W.Terminal) (tu : U.Terminal)
    (intD : ∀ i, 0<D.shadow.visit i) {φ : W.chordLabels ≃ U.chordLabels}
    (sign : ∀ k, sg k.val=uv (φ k).val) (C : TreeClock D E φ)
    (L : DescendingOutsideIntervals (Option W.chordLabels))
    (subset : ∀ j, Icc (L.left j) (L.right j) ⊆ D.exitGap j)
    (od : ∀ i : W.ActiveLabel, i.val∈W.arrows → ∀ b, ∃ j,
       D.shadow.visit (D.labels i,b) ∈ Ioo (L.left j) (L.right j))
    (oe : ∀ i : U.ActiveLabel, i.val∈U.arrows → ∀ b, ∃ j,
       C.f.symm (E.shadow.visit (E.labels i,b)) ∈ Ioo (L.left j) (L.right j))
    (P Q : AmbientIsotopy ProjectionPlane)
    {r : ℝ} (hr : 0<r) {chart : ProjectionPlane ≃ₜ ProjectionPlane}
    (disk : DiskPeriod L r chart (P.homeomorph 1 ∘ D.shadow.curve) (Q.homeomorph 1 ∘ (E.shadow.curve ∘ C.f)))
    (p q : ℕ → Bool) (eq : ∀ k : W.chordLabels, p k.val=q (φ k).val) :
    SameOrientedType (D.corner p) (E.corner q) := by
  classical
  let V : Set ℝ := D.chordTimes
  let g := seedHeight D p
  have inside : V ⊆ Ioo (0:ℝ) 1 := by
    intro t ht; obtain ⟨k,v,rfl⟩ := D.mem_chordTimes.mp ht
    exact ⟨intD _,(D.shadow.inPeriod _).2⟩
  have dis := avoid subset
  have dr (k : W.chordLabels) (v : Bool) : chordVisit D k v ∈ V := D.mem_chordTimes.mpr ⟨_,_,rfl⟩
  have ftime (k : U.chordLabels) (v : Bool) :
      C.f.symm (chordVisit E k v) = chordVisit D (φ.symm k) v := by
    apply C.f.injective
    rw [C.f.apply_symm_apply,C.visit,φ.apply_symm_apply]
  have dArr (i : W.ActiveLabel) (ha : i.val∈W.arrows) (b) : D.shadow.visit (D.labels i,b) ∈ L.outside := by
    obtain ⟨j,h⟩ := od i ha b; exact mem_iUnion.mpr ⟨j,Ioo_subset_Icc_self h⟩
  have eArr (i : U.ActiveLabel) (ha : i.val∈U.arrows) (b) : C.f.symm (E.shadow.visit (E.labels i,b)) ∈ L.outside := by
    obtain ⟨j,h⟩ := oe i ha b; exact mem_iUnion.mpr ⟨j,Ioo_subset_Icc_self h⟩
  have dval (k : W.chordLabels) (v : Bool) :
      siteValue L g (chordVisit D k v) = g (chordVisit D k v) := by
    simp [siteValue,Set.disjoint_left.mp dis (dr k v)]
  have in01 (j) : 0 < L.left j ∧ L.right j < 1 := by
    have l := subset j (left_mem_Icc.mpr (L.nondegenerate j).le)
    have h := subset j (right_mem_Icc.mpr (L.nondegenerate j).le)
    have end_le : D.exitTime j ≤ 1 := by cases j with
                                         | none => exact le_rfl
                                         | some k => exact (D.shadow.inPeriod _).2.le
    exact ⟨(D.prev_nonneg _).trans_lt l.1,h.2.trans_le end_le⟩
  apply compare_reclocked_after_motion L in01 (V:=V) (Finset.finite_toSet _) inside dis g D.shadow E.shadow
    C.f C.mono C.zero C.one P Q hr disk (bits _ _ _ _ p) (bits _ _ _ _ q) (coverage D dArr dr)
  · rintro ⟨j,b⟩
    let i := E.labels.symm j
    have hj : E.labels i=j := E.labels.apply_symm_apply _
    rw [←hj]
    rcases Finset.mem_union.mp i.property with a|k
    · exact Or.inr (eArr i a b)
    · let v : U.chordLabels := ⟨i.val,k⟩
      change C.f.symm (chordVisit E v b) ∈ V ∪ L.outside
      rw [ftime]; exact Or.inl (dr _ _)
  · intro j
    let i := D.labels.symm j
    have hj : D.labels i=j := D.labels.apply_symm_apply _
    rw [←hj]
    rcases Finset.mem_union.mp i.property with a|k
    · rw [arrow_bit D ow tw i a p]
      simp only [ite_true,siteValue,dArr i a]
      exact neg_lt_neg (visit_order D ow i)
    · let v : W.chordLabels := ⟨i.val,k⟩
      change if _ then siteValue L g (chordVisit D v true) < siteValue L g (chordVisit D v false)
        else siteValue L g (chordVisit D v false) < siteValue L g (chordVisit D v true)
      simp only [dval]
      exact seedFits D p (D.labels i)
  · intro j
    let i := E.labels.symm j
    have hj : E.labels i=j := E.labels.apply_symm_apply _
    rw [←hj]
    rcases Finset.mem_union.mp i.property with a|k
    · rw [arrow_bit E ou tu i a q]
      simp only [ite_true,Function.comp_apply,siteValue,eArr i a]
      apply neg_lt_neg
      exact (C.mono.lt_iff_lt).mp (by simpa using visit_order E ou i)
    · let v : U.chordLabels := ⟨i.val,k⟩
      let w := φ.symm v
      have matchbits : bits U uv E.shadow E.labels q (E.labels i) =
          bits W sg D.shadow D.labels p (D.labels (activeChord w)) := by
        change bits U uv E.shadow E.labels q (E.labels (activeChord v)) = _
        rw [chord_bit E ou v q,chord_bit D ow w p,sign w,eq w]
        simp [w]
      change if _ then siteValue L g (C.f.symm (chordVisit E v true)) < siteValue L g (C.f.symm (chordVisit E v false))
        else siteValue L g (C.f.symm (chordVisit E v false)) < siteValue L g (C.f.symm (chordVisit E v true))
      simp only [matchbits,ftime,dval]
      exact seedFits D p (D.labels (activeChord w))

/-- For matched terminal words, all knot comparisons for all resolution corners
follow from the common disk for the stationary core and the corresponding
connector intervals. The marked height signs are constructed from the words. -/
theorem compare_terminal_in_disk (D : Drawing W sg) (E : Drawing U uv)
    (ow : W.Ordered) (ou : U.Ordered) (tw : W.Terminal) (tu : U.Terminal)
    (intD : ∀ i, 0<D.shadow.visit i) {φ : W.chordLabels ≃ U.chordLabels}
    (sign : ∀ k, sg k.val=uv (φ k).val) (C : TreeClock D E φ)
    (L : DescendingOutsideIntervals (Option W.chordLabels))
    (subset : ∀ j, Icc (L.left j) (L.right j) ⊆ D.exitGap j)
    (od : ∀ i : W.ActiveLabel, i.val∈W.arrows → ∀ b, ∃ j,
       D.shadow.visit (D.labels i,b) ∈ Ioo (L.left j) (L.right j))
    (oe : ∀ i : U.ActiveLabel, i.val∈U.arrows → ∀ b, ∃ j,
       C.f.symm (E.shadow.visit (E.labels i,b)) ∈ Ioo (L.left j) (L.right j))
    {r : ℝ} (hr : 0<r) {chart : ProjectionPlane ≃ₜ ProjectionPlane}
    (disk : DiskPeriod L r chart D.shadow.curve (E.shadow.curve ∘ C.f))
    (p q : ℕ → Bool) (eq : ∀ k : W.chordLabels, p k.val=q (φ k).val) :
    SameOrientedType (D.corner p) (E.corner q) :=
  compare_terminal_after_motion D E ow ou tw tu intD sign C L subset od oe (.refl _) (.refl _) hr disk p q eq

#print axioms compare_terminal_after_motion
#print axioms compare_terminal_in_disk
end
end KnotRemanence.Oriented.PullValue.Drawing
