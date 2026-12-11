import ActualTerminalTree
import KnotRemanence.DescendingAlignedShadows
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set GPVPositionedWord
noncomputable section

variable {W : GPVPositionedWord} {sg : ℕ → Bool} (D : Drawing W sg)

/-- There is one complementary edge ending at each second chord visit,
and a final edge ending at the seam. -/
def exitTime : Option W.chordLabels → ℝ
  | none => 1
  | some k => chordVisit D k true

def exitGap (k : Option W.chordLabels) :=
  Ioo (D.prev (D.exitTime k)) (D.exitTime k)

theorem exit_pos (ow : W.Ordered) (k : Option W.chordLabels) : 0<D.exitTime k := by
  cases k with
  | none => exact zero_lt_one
  | some k => exact (D.shadow.inPeriod _).1.trans_lt (D.chord_first_lt ow k)

theorem exitGap_nonempty (ow : W.Ordered) (k : Option W.chordLabels) : (D.exitGap k).Nonempty :=
  Set.nonempty_Ioo.mpr (D.prev_lt (D.exit_pos ow k))

theorem exitTime_inj : Function.Injective D.exitTime := by
  have lt (q : W.chordLabels) : chordVisit D q true<1 := (D.shadow.inPeriod _).2
  rintro (_|k) (_|j) eq
  · rfl
  · exact ((lt j).ne' eq).elim
  · exact ((lt k).ne eq).elim
  · apply congrArg some
    apply Subtype.ext
    exact congrArg (fun v : W.ActiveLabel => v.val) (D.labels.injective (congrArg Prod.fst (D.shadow.distinct eq)))

private theorem exit_le_prev {k j : Option W.chordLabels} (lt : D.exitTime k<D.exitTime j) :
    D.exitTime k≤D.prev (D.exitTime j) := by
  cases k with
  | some k => exact D.before_prev lt
  | none =>
    have hj : D.exitTime j≤1 := by cases j; rfl; exact (D.shadow.inPeriod _).2.le
    exact (lt.not_ge hj).elim

theorem exitGap_disjoint : Pairwise (fun k j => Disjoint (D.exitGap k) (D.exitGap j)) := by
  intro k j ne
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne (D.exitTime_inj.ne ne) with lt|gt
  · exact ((hx.2.trans_le (D.exit_le_prev lt)).trans hy.1).false
  · exact ((hy.2.trans_le (D.exit_le_prev gt)).trans hx.1).false

private theorem ordinary_not_chord (ow : W.Ordered) (i : W.ActiveLabel) (arr : i.val∈W.arrows) (b : Bool) :
    D.shadow.visit (D.labels i,b)∉D.chordTimes := by
  rintro h
  obtain ⟨k,v,eq⟩ := D.mem_chordTimes.mp h
  have label := D.labels.injective (congrArg Prod.fst (D.shadow.distinct eq))
  have hn : k.val=i.val := congrArg Subtype.val label
  exact ow.separate arr (hn ▸ k.property)

/-- Every ordinary visit lies on a unique complementary open edge. This
includes visits after the final singular site and works with an empty chord set. -/
theorem ordinary_exitGap (ow : W.Ordered) (term : W.Terminal) (interior : ∀ q, 0<D.shadow.visit q)
    (i : W.ActiveLabel) (arr : i.val∈W.arrows) (b : Bool) :
    ∃! k, D.shadow.visit (D.labels i,b)∈D.exitGap k := by
  let t := D.shadow.visit (D.labels i,b)
  let after := insert (1:ℝ) (D.chordTimes.filter (t<·))
  let u := after.min' (Finset.insert_nonempty ..)
  have um : u∈after := Finset.min'_mem ..
  have tu : t<u := by
    rcases Finset.mem_insert.mp um with e|h
    · rw [e]; exact (D.shadow.inPeriod _).2
    · exact (Finset.mem_filter.mp h).2
  have gap : D.prev u<t := by
    rcases D.prev_cases u with z|⟨k,v,eq,pu⟩
    · rw [z]; exact interior _
    · rw [←eq] at pu ⊢
      by_contra! bad
      have ne : chordVisit D k v≠t := fun h =>
        D.ordinary_not_chord ow i arr b (D.mem_chordTimes.mpr ⟨k,v,h⟩)
      have a : chordVisit D k v ∈ after :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨D.mem_chordTimes.mpr ⟨_,_,rfl⟩,lt_of_le_of_ne bad ne.symm⟩)
      exact pu.not_ge (Finset.min'_le _ _ a)
  have toExit : ∃ q, u=D.exitTime q := by
    rcases Finset.mem_insert.mp um with e|h
    · exact ⟨none,e⟩
    · obtain ⟨k,v,eq⟩ := D.mem_chordTimes.mp (Finset.mem_filter.mp h).1
      cases v
      · exact (D.incoming_clear ow term k (D.labels i,b) (eq.symm ▸ (show t∈Ioo (D.prev u) u from ⟨gap,tu⟩))).elim
      · exact ⟨some k,eq.symm⟩
  obtain ⟨k,uk⟩ := toExit
  have inside : t∈D.exitGap k := by unfold exitGap; rw [←uk]; exact ⟨gap,tu⟩
  refine ⟨k,inside,fun j hj => ?_⟩
  by_contra ne
  exact Set.disjoint_left.mp (D.exitGap_disjoint ne) hj inside

theorem incoming_disjoint_exitGap (k : W.chordLabels) (j : Option W.chordLabels) :
    Disjoint (D.incoming k) (D.exitGap j) := by
  intro u hu hv x hx
  have core := hu hx
  have outside := hv hx
  by_cases le : chordVisit D k false < D.exitTime j
  · exact (outside.1.not_ge (core.2.trans (D.before_prev le))).elim
  · cases j with
    | none => exact (le (D.shadow.inPeriod _).2).elim
    | some i =>
      have ne : chordVisit D k false≠chordVisit D i true := fun e =>
        Bool.noConfusion (congrArg Prod.snd (D.shadow.distinct e))
      have gap := D.before_prev (lt_of_le_of_ne (le_of_not_gt le) ne.symm)
      exact (outside.2.not_ge (gap.trans core.1)).elim

private theorem trim_gap {a b : ℝ} (gap : a<b) (s : Finset ℝ) :
    ∃ l r, a<l ∧ r<b ∧ l<r ∧ ∀ x∈s, x∈Ioo a b → x∈Ioo l r := by
  classical
  let inside := s.filter (·∈Ioo a b)
  by_cases ne : inside.Nonempty
  · let mn := inside.min' ne
    let mx := inside.max' ne
    have hm : mn∈Ioo a b := (Finset.mem_filter.mp (inside.min'_mem ne)).2
    have hM : mx∈Ioo a b := (Finset.mem_filter.mp (inside.max'_mem ne)).2
    have order : mn≤mx := inside.le_max' mn (inside.min'_mem ne)
    refine ⟨(a+mn)/2,(b+mx)/2,by linarith [hm.1],by linarith [hM.2],by linarith,fun x hx h => ?_⟩
    have ix : x∈inside := Finset.mem_filter.mpr ⟨hx,h⟩
    have l : mn≤x := inside.min'_le _ ix
    have r : x≤mx := inside.le_max' _ ix
    exact ⟨by linarith [hm.1],by linarith [hM.2]⟩
  · exact ⟨(2*a+b)/3,(a+2*b)/3,by linarith,by linarith,by linarith,
      fun x hx h => (ne ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩).elim⟩

/-- Shorten every complementary arc inside its two attachment points, while
retaining every prescribed point of the open gap. Thus closed arc intervals
are pairwise disjoint; a second drawing's visits can be included as well. -/
theorem connector_intervals (ow : W.Ordered) (sites : Finset ℝ) :
    ∃ K : DescendingOutsideIntervals (Option W.chordLabels),
      (∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) ∧
      ∀ j t, t∈sites → t∈D.exitGap j → t∈Ioo (K.left j) (K.right j) := by
  classical
  choose l r left right ne retain using
    fun j : Option W.chordLabels => trim_gap (D.prev_lt (D.exit_pos ow j)) sites
  have incl (j) : Icc (l j) (r j) ⊆ D.exitGap j :=
    fun _ h => ⟨(left j).trans_le h.1,h.2.trans_lt (right j)⟩
  exact ⟨⟨l,r,ne,fun i j h => (D.exitGap_disjoint h).mono (incl i) (incl j)⟩,incl,retain⟩

/-- All ordinary visits of a terminal drawing lie in these concrete
disjoint connector interiors. Each first-visit edge and its endpoints
are disjoint from every closed connector interval. -/
theorem terminal_connectors (ow : W.Ordered) (term : W.Terminal)
    (interior : ∀ q, 0<D.shadow.visit q) :
    ∃ K : DescendingOutsideIntervals (Option W.chordLabels),
      (∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) ∧
      (∀ i : W.ActiveLabel, i.val∈W.arrows → ∀ b, ∃ j,
        D.shadow.visit (D.labels i,b)∈Ioo (K.left j) (K.right j)) ∧
      ∀ k j, Disjoint (D.incoming k) (Icc (K.left j) (K.right j)) := by
  let sites := Finset.univ.image D.shadow.visit
  obtain ⟨K,subset,retain⟩ := D.connector_intervals ow sites
  refine ⟨K,subset,?_,fun k j => (D.incoming_disjoint_exitGap k j).mono_right (subset j)⟩
  intro i arr b
  obtain ⟨j,hj,_⟩ := D.ordinary_exitGap ow term interior i arr b
  exact ⟨j,retain j _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hj⟩

end
end KnotRemanence.Oriented.PullValue.Drawing
