import Intrexagon.FixedReturn.HeightGraph
import Intrexagon.FixedReturn.Restoration
import Intrexagon.FixedReturn.OrderedChords

/-!
# An active original chord with a fixed retained trace

The parameterized family here uses the actual inverse height coordinates.
Its image is exactly the active original chord, the original uncut suffix,
and the fixed retained set.  All retained points stay fixed throughout.
Private ball and height bounds give geometric protection of the active
interior.  Return intersections reduce to the active chord.

The sum-domain family is a continuous parameterization of these traces.
Window endpoints may also occur in the retained set, so this parameterization
is not asserted to be injective across those duplicated endpoint labels.
-/

namespace Trefoil.FixedReturn
open Set Metric OneHole.Extraction
open scoped Topology
noncomputable section

namespace HeightCoordinates

/-- The active source window together with an arbitrary fixed retained set.
The active parameter and window parameter are original source parameters. -/
def retainedFamily {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r : ℝ}
    (H : HeightCoordinates K p l r) (c e : ℝ) (R : Set Space)
    (d : ℝ) : Icc c e ⊕ R → Space :=
  Sum.elim (fun t => H.advance c d t) Subtype.val

/-- Joint continuity of the entire active-plus-retained parameterization,
including the zero cut. Continuity is derived from the original curve. -/
theorem retainedFamily_joint_continuous
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (ce : c ≤ e) (nonzero : p (deriv K.curve c) ≠ 0) (R : Set Space) :
    Continuous (fun z : Icc c e × (Icc c e ⊕ R) => H.retainedFamily c e R z.1 z.2) := by
  have active := H.advance_joint_continuous hc he ce nonzero
  have fixed : Continuous (fun z : Icc c e × R => (z.2 : Space)) :=
    continuous_subtype_val.comp continuous_snd
  have total := (active.sumElim fixed).comp
    (Homeomorph.prodSumDistrib (X := Icc c e) (Y := Icc c e) (Z := R)).continuous
  convert total using 1
  funext z
  rcases z with ⟨d, t | x⟩ <;> rfl

theorem retainedFamily_fixes_retained
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r : ℝ}
    (H : HeightCoordinates K p l r) (c e d : ℝ) (R : Set Space) (x : R) :
    H.retainedFamily c e R d (Sum.inr x) = x := rfl

theorem retainedFamily_range
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) (R : Set Space)
    (hc : c ∈ Icc l r) (he : e ∈ Icc l r) (hd : d ∈ Icc c e) :
    range (H.retainedFamily c e R d) =
      R ∪ (chordTrace K.curve c d ∪ K.curve '' Icc d e) := by
  have image : range (H.retainedFamily c e R d) = R ∪ H.advance c d '' Icc c e := by
    ext y
    constructor
    · rintro ⟨t | x, rfl⟩
      · exact Or.inr ⟨t, t.property, rfl⟩
      · exact Or.inl x.property
    · rintro (hy | ⟨t, ht, rfl⟩)
      · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
      · exact ⟨Sum.inl ⟨t, ht⟩, rfl⟩
  rw [image, H.advance_image hc he hd]
  rfl

theorem retainedFamily_zero_cut
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (R : Set Space)
    (hc : c ∈ Icc l r) (he : e ∈ Icc l r) (ce : c ≤ e) :
    range (H.retainedFamily c e R c) = R ∪ K.curve '' Icc c e := by
  rw [H.retainedFamily_range R hc he (left_mem_Icc.mpr ce), chordTrace_self]
  rw [union_eq_right.mpr (show {K.curve c} ⊆ K.curve '' Icc c e from
    fun y hy => by rcases mem_singleton_iff.mp hy with rfl; exact ⟨c, ⟨le_rfl, ce⟩, rfl⟩)]

theorem retainedFamily_final_cut
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (R : Set Space)
    (hc : c ∈ Icc l r) (he : e ∈ Icc l r) (ce : c ≤ e) :
    range (H.retainedFamily c e R e) = R ∪ chordTrace K.curve c e := by
  rw [H.retainedFamily_range R hc he (right_mem_Icc.mpr ce), Icc_self, image_singleton]
  rw [union_eq_left.mpr (singleton_subset_iff.mpr (right_mem_chordTrace K.curve c e))]

theorem compact_retainedFamily_range
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) {R : Set Space} (compactR : IsCompact R)
    (hc : c ∈ Icc l r) (he : e ∈ Icc l r) (hd : d ∈ Icc c e) :
    IsCompact (range (H.retainedFamily c e R d)) := by
  rw [H.retainedFamily_range R hc he hd]
  exact compactR.union ((compact_chordTrace K.curve c d).union
    (isCompact_Icc.image K.analytic.continuous))

/-- Every point of the active graph stays in the original convex private ball. -/
theorem advance_mem_ball
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e t ρ : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) (ht : t ∈ Icc c e) (o : Space)
    (near : ∀ s ∈ Icc c e, K.curve s ∈ ball o ρ) : H.advance c d t ∈ ball o ρ := by
  have image := mem_image_of_mem (H.advance c d) ht
  rw [H.advance_image hc he hd] at image
  rcases image with ⟨u, hu, eq⟩ | ⟨s, hs, eq⟩
  · rw [←eq]
    exact convex_ball o ρ (near c (left_mem_Icc.mpr (hd.1.trans hd.2))) (near d hd)
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  · rw [←eq]
    exact near s ⟨hd.1.trans hs.1, hs.2⟩

/-- The active open window avoids any retained set outside its private ball
or outside its open height slab. This remains true at every active cut. -/
theorem active_interior_disjoint_retained
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e ρ : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) (o : Space)
    (near : ∀ s ∈ Icc c e, K.curve s ∈ ball o ρ)
    {R : Set Space}
    (safe : ∀ x ∈ R, ρ ≤ dist x o ∨ p x ≤ p (K.curve c) ∨ p (K.curve e) ≤ p x) :
    Disjoint (H.advance c d '' Ioo c e) R := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ hx
  have tmem := (Icc_subset_Icc hc.1 he.2) (Ioo_subset_Icc_self ht)
  have lower : p (K.curve c) < p (H.advance c d t) := by
    rw [H.advance_height hc he hd (Ioo_subset_Icc_self ht)]
    exact H.increasing hc tmem ht.1
  have upper : p (H.advance c d t) < p (K.curve e) := by
    rw [H.advance_height hc he hd (Ioo_subset_Icc_self ht)]
    exact H.increasing tmem he ht.2
  rcases safe _ hx with far | low | high
  · exact not_le_of_gt (H.advance_mem_ball hc he hd (Ioo_subset_Icc_self ht) o near) far
  · exact not_le_of_gt lower low
  · exact not_le_of_gt upper high

/-- An equality with the protected retained set can occur only at a window
endpoint; there are no hidden mixed interior intersections. -/
theorem retained_intersection_only_endpoints
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e t ρ : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) (ht : t ∈ Icc c e) (o : Space)
    (near : ∀ s ∈ Icc c e, K.curve s ∈ ball o ρ)
    {R : Set Space}
    (safe : ∀ x ∈ R, ρ ≤ dist x o ∨ p x ≤ p (K.curve c) ∨ p (K.curve e) ≤ p x)
    (hit : H.advance c d t ∈ R) : t = c ∨ t = e := by
  by_contra outside
  have inside : t ∈ Ioo c e :=
    ⟨lt_of_le_of_ne ht.1 (fun eq => outside (Or.inl eq.symm)),
      lt_of_le_of_ne ht.2 (fun eq => outside (Or.inr eq))⟩
  exact Set.disjoint_left.mp (H.active_interior_disjoint_retained hc he hd o near safe)
    ⟨t, inside, rfl⟩ hit

/-- At a contact-free original return, all active-window intersections with
the complete fixed return come from the inserted chord, never the suffix. -/
theorem active_return_intersection
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d e f : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) (ac : a < c) (ef : e < f) (short : f < a+1)
    (regular : ¬contact K a f) :
    (H.advance c d '' Icc c e) ∩ chordTrace K.curve a f =
      chordTrace K.curve c d ∩ chordTrace K.curve a f := by
  have suffix_clear := original_interval_misses_regular_return K (ac.trans_le hd.1) ef short regular
  change Disjoint (K.curve '' Icc d e) (chordTrace K.curve a f) at suffix_clear
  rw [H.advance_image hc he hd, union_inter_distrib_right]
  change (chordTrace K.curve c d ∩ chordTrace K.curve a f) ∪
    ((K.curve '' Icc d e) ∩ chordTrace K.curve a f) = _
  rw [Set.disjoint_iff_inter_eq_empty.mp suffix_clear, union_empty]

/-- With the fixed retained set already clear of an open return, every
remaining return intersection of the complete trace is an active-chord hit. -/
theorem retainedFamily_open_return_intersection
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d e f : ℝ}
    (H : HeightCoordinates K p l r) (R : Set Space)
    (hc : c ∈ Icc l r) (he : e ∈ Icc l r) (hd : d ∈ Icc c e)
    (ac : a < c) (ef : e < f) (short : f < a+1) (regular : ¬contact K a f)
    (retained_clear : Disjoint R (edge (K.curve a) (K.curve f) '' Ioo (0 : ℝ) 1)) :
    range (H.retainedFamily c e R d) ∩ (edge (K.curve a) (K.curve f) '' Ioo (0 : ℝ) 1) =
      chordTrace K.curve c d ∩ (edge (K.curve a) (K.curve f) '' Ioo (0 : ℝ) 1) := by
  have suffix_clear := (original_interval_misses_regular_return K
    (ac.trans_le hd.1) ef short regular).mono_right (image_mono Ioo_subset_Icc_self)
  rw [H.retainedFamily_range R hc he hd, union_inter_distrib_right,
    Set.disjoint_iff_inter_eq_empty.mp retained_clear, empty_union, union_inter_distrib_right,
    Set.disjoint_iff_inter_eq_empty.mp suffix_clear, union_empty]

end HeightCoordinates

namespace OrderedWindows

/-- The concrete ordered stage is the image of the constructed original
height-graph family, with precisely the same fixed return and earlier edits. -/
theorem stageTrace_eq_height_family
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n) (i : Fin n)
    {p : Space →L[ℝ] ℝ} {l r d : ℝ} (H : HeightCoordinates K p l r)
    (hl : W.left i ∈ Icc l r) (hr : W.right i ∈ Icc l r)
    (hd : d ∈ Icc (W.left i) (W.right i)) :
    W.stageTrace K.curve i d =
      range (H.retainedFamily (W.left i) (W.right i) (W.fixedTrace K.curve i) d) := by
  rw [W.stageTrace_decomposition K.curve i hd, H.retainedFamily_range _ hl hr hd]

/-- One fixed parameter domain and a jointly continuous map realize the
entire ordered stage, starting at the preceding prefix and ending at the next.
This trace cover does not assert injectivity across its two summands. -/
theorem continuous_stage_parameterization
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n) (i : Fin n)
    {p : Space →L[ℝ] ℝ} {l r : ℝ} (H : HeightCoordinates K p l r)
    (hl : W.left i ∈ Ioo l r) (hr : W.right i ∈ Icc l r)
    (nonzero : p (deriv K.curve (W.left i)) ≠ 0) :
    ∃ F : Icc (W.left i) (W.right i) →
        (Icc (W.left i) (W.right i) ⊕ W.fixedTrace K.curve i) → Space,
      Continuous (fun z : Icc (W.left i) (W.right i) ×
        (Icc (W.left i) (W.right i) ⊕ W.fixedTrace K.curve i) => F z.1 z.2) ∧
      (∀ d, range (F d) = W.stageTrace K.curve i d) ∧
      (∀ d x, F d (Sum.inr x) = x) ∧
      range (F ⟨W.left i, left_mem_Icc.mpr (W.order i).2.1.le⟩) = W.prefixTrace K.curve i.val ∧
      range (F ⟨W.right i, right_mem_Icc.mpr (W.order i).2.1.le⟩) =
        W.prefixTrace K.curve (i.val+1) := by
  let F (d : Icc (W.left i) (W.right i)) :=
    H.retainedFamily (W.left i) (W.right i) (W.fixedTrace K.curve i) d
  have images (d : Icc (W.left i) (W.right i)) : range (F d) = W.stageTrace K.curve i d :=
    (W.stageTrace_eq_height_family i H (Ioo_subset_Icc_self hl) hr d.property).symm
  refine ⟨F, H.retainedFamily_joint_continuous hl hr (W.order i).2.1.le nonzero _,
    images, fun _ _ => rfl, ?_, ?_⟩
  · rw [images, W.stageTrace_left]
  · rw [images, W.stageTrace_right]

end OrderedWindows
end
end Trefoil.FixedReturn
