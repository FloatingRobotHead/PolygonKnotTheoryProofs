import TerminalConnectorIntervals
import TranslationClocks
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set Filter Topology GPVPositionedWord GPVPositionedWord.Weight
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool}

structure TreeClock (D : Drawing W s) (F : Drawing V t) (r : W.chordLabels ≃ V.chordLabels) where
  f : ℝ ≃ₜ ℝ
  mono : StrictMono f
  zero : f 0=0
  one : f 1=1
  germs : ∀ j b, ∀ᶠ x in 𝓝 (chordVisit D j b), f x=chordVisit F (r j) b+(x-chordVisit D j b)

def anchor {J : Type*} (x : J → ℝ) : Bool ⊕ J → ℝ
  | .inl false => 0
  | .inl true => 1
  | .inr i => x i

theorem anchor_inj {J : Type*} (x : J→ℝ) (hx : Function.Injective x)
    (inside : ∀ i, x i∈Ioo 0 1) : Function.Injective (anchor x) := by
  rintro ((_|_)|i) ((_|_)|j) h
  all_goals first | rfl | exact congrArg Sum.inr (hx h) | exact ((inside _).1.ne h).elim | exact ((inside _).1.ne' h).elim |
    exact ((inside _).2.ne h).elim | exact ((inside _).2.ne' h).elim | norm_num [anchor] at h

theorem anchor_increasing {J : Type*} (x y : J → ℝ) (xs : ∀ i, x i ∈ Ioo 0 1)
    (ys : ∀ i, y i ∈ Ioo 0 1) (ord : ∀ i j, x i < x j → y i < y j) :
    ∀ i j, anchor x i < anchor x j → anchor y i < anchor y j := by
  rintro ((_|_)|i) ((_|_)|j) h
  all_goals first | exact h | exact (ys _).1 | exact (ys _).2 | exact ord _ _ h |
    exact ((xs _).1.not_ge h.le).elim | exact ((xs _).2.not_ge h.le).elim

/-- Bare equality after placing the seam off every crossing gives a common
based real clock. It is an exact translation near every singular visit. -/
theorem tree_clock {X Y : Node} (D : Drawing X.1.val X.2) (F : Drawing Y.1.val Y.2)
    (intD : ∀ q, 0<D.shadow.visit q) (intF : ∀ q, 0<F.shadow.visit q) (same : bare X = bare Y) :
    ∃ r : X.1.val.chordLabels ≃ Y.1.val.chordLabels,
      (∀ j, X.2 j.val=Y.2 (r j).val) ∧ Nonempty (TreeClock D F r) := by
  obtain ⟨r,sign,ord⟩ := bare_chord_visits D F same
  let x := fun q : X.1.val.chordLabels × Bool => chordVisit D q.1 q.2
  let y := fun q : X.1.val.chordLabels × Bool => chordVisit F (r q.1) q.2
  have hx : Function.Injective x := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    obtain ⟨eq,eq'⟩ := Prod.mk.inj (D.shadow.distinct eq)
    exact Prod.ext (Subtype.ext (congrArg (fun v : X.1.val.ActiveLabel => v.val) (D.labels.injective eq))) eq'
  have ix (i) : x i∈Ioo 0 1 := ⟨intD _,(D.shadow.inPeriod _).2⟩
  have iy (i) : y i∈Ioo 0 1 := ⟨intF _,(F.shadow.inPeriod _).2⟩
  have inj := anchor_inj x hx ix
  have monotone := anchor_increasing x y ix iy (fun i j => (ord i.1 j.1 i.2 j.2).mp)
  obtain ⟨f,hm,hg⟩ := finite_translation_clock (anchor x) (anchor y) inj monotone
  have ev (i) : f (anchor x i)=anchor y i := by simpa using (hg i).self_of_nhds
  exact ⟨r,sign,⟨⟨f,hm,ev (.inl false),ev (.inl true),fun j b => hg (.inr (j,b))⟩⟩⟩

namespace TreeClock
variable {D : Drawing W s} {F : Drawing V t} {r : W.chordLabels ≃ V.chordLabels} (C : TreeClock D F r)

theorem visit (k : W.chordLabels) (b : Bool) : C.f (chordVisit D k b)=chordVisit F (r k) b := by
  simpa using (C.germs k b).self_of_nhds

theorem prev (u : ℝ) : C.f (D.prev u) = F.prev (C.f u) := by
  apply le_antisymm
  · rcases D.prev_cases u with eq|⟨k,b,eq,h⟩
    · rw [eq,C.zero]; exact F.prev_nonneg _
    · rw [←eq,C.visit]; apply F.before_prev
      rw [← C.visit,eq]; exact C.mono h
  · rcases F.prev_cases (C.f u) with eq|⟨j,b,eq,h⟩
    · rw [eq,←C.zero]; exact C.mono.monotone (D.prev_nonneg u)
    · obtain ⟨k,rfl⟩ := r.surjective j
      rw [←eq,←C.visit]
      apply C.mono.monotone (D.before_prev _)
      exact C.mono.lt_iff_lt.mp (by rwa [C.visit,eq])

theorem incoming_iff (j : W.chordLabels) (u : ℝ) :
    u∈D.incoming j ↔ C.f u∈F.incoming (r j) := by
  simp only [incoming,mem_Icc,←C.visit,←C.prev,C.mono.le_iff_le]

theorem exitTime (j : Option W.chordLabels) : C.f (D.exitTime j)=F.exitTime (j.map r) := by
  cases j
  · exact C.one
  · exact C.visit _ true

theorem exitGap_iff (j : Option W.chordLabels) (u : ℝ) :
    u∈D.exitGap j ↔ C.f u∈F.exitGap (j.map r) := by
  simp only [exitGap,mem_Ioo,←C.exitTime,←C.prev,C.mono.lt_iff_lt]

/-- One trimmed family serves both drawings. All their ordinary visits lie
in the strict interiors, in common clock coordinates. Both complete
first-visit trees miss every closed interval of the family. -/
theorem common_connectors (ow : W.Ordered) (ov : V.Ordered) (tw : W.Terminal) (tv : V.Terminal)
    (intD : ∀ q, 0<D.shadow.visit q) (intF : ∀ q, 0<F.shadow.visit q) :
    ∃ K : DescendingOutsideIntervals (Option W.chordLabels),
      (∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) ∧
      (∀ j u, u∈Icc (K.left j) (K.right j) → C.f u∈F.exitGap (j.map r)) ∧
      (∀ i : W.ActiveLabel, i.val∈W.arrows → ∀ b, ∃ j,
        D.shadow.visit (D.labels i,b)∈Ioo (K.left j) (K.right j)) ∧
      (∀ i : V.ActiveLabel, i.val∈V.arrows → ∀ b, ∃ j,
        C.f.symm (F.shadow.visit (F.labels i,b))∈Ioo (K.left j) (K.right j)) ∧
      ∀ j k u, u∈Icc (K.left j) (K.right j) → u∉D.incoming k ∧ C.f u∉F.incoming (r k) := by
  let a := Finset.univ.image D.shadow.visit
  let b := Finset.univ.image (fun q => C.f.symm (F.shadow.visit q))
  obtain ⟨K,inside,retain⟩ := D.connector_intervals ow (a∪b)
  refine ⟨K,inside,fun j u h => (C.exitGap_iff j u).mp (inside j h),?_,?_,?_⟩
  · intro i arr v
    obtain ⟨j,h,_⟩ := D.ordinary_exitGap ow tw intD i arr v
    exact ⟨j,retain j _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) h⟩
  · intro i arr v
    obtain ⟨j,h,_⟩ := F.ordinary_exitGap ov tv intF i arr v
    let j' := j.map r.symm
    have id : j'.map r=j := by cases j <;> simp [j']
    refine ⟨j',retain j' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) ((C.exitGap_iff j' _).mpr ?_)⟩
    rwa [C.f.apply_symm_apply,id]
  · intro j k u hu
    have h : u∉D.incoming k := fun mem =>
      Set.disjoint_left.mp (D.incoming_disjoint_exitGap k j) mem (inside j hu)
    exact ⟨h,fun mem => h ((C.incoming_iff k u).mpr mem)⟩

end TreeClock
end
end KnotRemanence.Oriented.PullValue.Drawing
