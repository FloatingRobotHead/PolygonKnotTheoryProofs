import TerminalTreeDisk
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set Filter Topology GPVPositionedWord MarkedPlane
noncomputable section
variable {W : GPVPositionedWord} {sg : ℕ→Bool} (D : Drawing W sg)

/-- The seam has a single point in the based parameter fiber. -/
theorem seam_fiber (inter : ∀ q,0<D.shadow.visit q) {x : ℝ} (hx : x∈Ico 0 1)
    (eq : D.shadow.curve x=D.shadow.curve 0) : x=0 := by
  by_contra ne
  obtain ⟨j,b,_,h⟩ := D.shadow.complete x hx 0 (by norm_num) ne eq
  exact (inter (j,!b)).ne h

theorem exitGap_not_chord {j : Option W.chordLabels} {x : ℝ} (hx : x∈D.exitGap j)
    (k : W.chordLabels) (b : Bool) : x≠chordVisit D k b := by
  intro eq
  have h : chordVisit D k b<D.exitTime j := eq ▸ hx.2
  exact hx.1.not_ge (eq ▸ D.before_prev h)

theorem exitGap_off_forest (ow : W.Ordered) (term : W.Terminal) (inter : ∀ q,0<D.shadow.visit q)
    {j : Option W.chordLabels} {x : ℝ} (hx : x∈D.exitGap j) : D.shadow.curve x ∉ D.forest Finset.univ := by
  have xp : 0<x := (D.prev_nonneg _).trans_lt hx.1
  have x1 : x<1 := hx.2.trans_le (by cases j; exact le_rfl; exact (D.shadow.inPeriod _).2.le)
  have period : x∈Ico (0:ℝ) 1 := ⟨xp.le,x1⟩
  have visit (k : W.chordLabels) (b : Bool) : D.shadow.curve (chordVisit D k b)≠D.shadow.curve x := by
    intro eq
    rcases D.chord_partner b period eq with h|h <;> exact D.exitGap_not_chord hx _ _ h
  rintro (seam|edge)
  · exact xp.ne' (D.seam_fiber inter period seam)
  · obtain ⟨k,_,t,ht,eq⟩ := mem_iUnion₂.mp edge
    rcases ht.1.eq_or_lt with l|l
    · rw [←l] at eq
      rcases D.prev_cases (chordVisit D k false) with h|⟨k,b,h,_⟩
      · rw [h] at eq; exact xp.ne' (D.seam_fiber inter period eq.symm)
      · rw [←h] at eq; exact visit k b eq
    · rcases ht.2.eq_or_lt with h|r
      · rw [h] at eq; exact visit k false eq
      · have same := D.incoming_fiber ow term k ⟨l,r⟩ period eq
        exact Set.disjoint_left.mp (D.incoming_disjoint_exitGap k j) ht (same ▸ hx)

def connectorImages (K : DescendingOutsideIntervals (Option W.chordLabels)) :=
  ⋃ j, D.shadow.curve '' Icc (K.left j) (K.right j)

theorem connectorImages_compact (K : DescendingOutsideIntervals (Option W.chordLabels)) :
    IsCompact (D.connectorImages K) :=
  isCompact_iUnion fun _ => isCompact_Icc.image D.shadow.smooth.continuous

theorem exclude_connector_images (ow : W.Ordered) (term : W.Terminal) (inter : ∀ q,0<D.shadow.visit q)
    (K : DescendingOutsideIntervals (Option W.chordLabels)) (inside : ∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) :
    Disjoint (D.forest Finset.univ) (D.connectorImages K) := by
  apply Set.disjoint_left.mpr
  rintro x hx h
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp h
  exact D.exitGap_off_forest ow term inter (inside j ht) hx

/-- The same global disk separates the full incoming tree from compact
connector portions of *both* diagrams after the incoming trees coincide. -/
theorem shared_tree_disk {V : GPVPositionedWord} {tg : ℕ→Bool} (E : Drawing V tg)
    (ow : W.Ordered) (tw : W.Terminal) (iw : ∀ q,0<D.shadow.visit q)
    (ov : V.Ordered) (tv : V.Terminal) (iv : ∀ q,0<E.shadow.visit q)
    (H : ProjectionPlane ≃ₜ ProjectionPlane)
    (trees : H '' D.forest Finset.univ = E.forest Finset.univ)
    (P : DescendingOutsideIntervals (Option W.chordLabels)) (Q : DescendingOutsideIntervals (Option V.chordLabels))
    (p : ∀ j, Icc (P.left j) (P.right j) ⊆ D.exitGap j) (q : ∀ j, Icc (Q.left j) (Q.right j) ⊆ E.exitGap j) :
    RoundNear (E.forest Finset.univ) ((H '' D.connectorImages P ∪ E.connectorImages Q)ᶜ) := by
  apply E.terminal_tree_disk ov tv iv
  · exact (((D.connectorImages_compact P).image H.continuous).union (E.connectorImages_compact Q)).isClosed.isOpen_compl
  · intro x hx
    rintro (src|tgt)
    · obtain ⟨y,hy,rfl⟩ := src
      rw [←trees] at hx
      exact Set.disjoint_left.mp (D.exclude_connector_images ow tw iw P p) (H.injective.mem_set_image.mp hx) hy
    · exact Set.disjoint_left.mp (E.exclude_connector_images ov tv iv Q q) hx tgt
#print axioms shared_tree_disk
end
end KnotRemanence.Oriented.PullValue.Drawing
