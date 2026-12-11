module

public import KnotRemanence.AxialGauss
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

variable {T : Type*} [TopologicalSpace T]

theorem continuous_edgePoint {A B : T → Point3} (hA : Continuous A) (hB : Continuous B)
    {s : T → ℝ} (hs : Continuous s) :
    Continuous (fun t => edgePoint (A t) (B t) (s t)) := by
  apply continuous_pi
  intro i
  change Continuous (fun t => A t i + s t * (B t i-A t i))
  have hc : Continuous (fun p : Point3 => p i) := continuous_apply i
  exact (hc.comp hA).add (hs.mul ((hc.comp hB).sub (hc.comp hA)))

theorem AxialCross.continuous_determinant (N : Point3) {A B C D : T → Point3}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    Continuous (fun t => AxialCross.determinant N (A t) (B t) (C t) (D t)) :=
  continuous_scalarTriple (hB.sub hA) (hD.sub hC) continuous_const

theorem AxialCross.continuousAt_first (N : Point3) {A B C D : T → Point3}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D)
    {τ : T} (hδ : AxialCross.determinant N (A τ) (B τ) (C τ) (D τ) ≠ 0) :
    ContinuousAt (fun t => AxialCross.first N (A t) (B t) (C t) (D t)) τ :=
  (continuous_scalarTriple (hC.sub hA) (hD.sub hC) continuous_const).continuousAt.div
    (AxialCross.continuous_determinant N hA hB hC hD).continuousAt hδ

theorem AxialCross.continuousAt_second (N : Point3) {A B C D : T → Point3}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D)
    {τ : T} (hδ : AxialCross.determinant N (A τ) (B τ) (C τ) (D τ) ≠ 0) :
    ContinuousAt (fun t => AxialCross.second N (A t) (B t) (C t) (D t)) τ :=
  ((continuous_scalarTriple (hB.sub hA) (hC.sub hA) continuous_const).continuousAt.div
    (AxialCross.continuous_determinant N hA hB hC hD).continuousAt hδ).neg

theorem AxialCross.continuousAt_height (N : Point3) {A B C D : T → Point3}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D)
    {τ : T} (hδ : AxialCross.determinant N (A τ) (B τ) (C τ) (D τ) ≠ 0) :
    ContinuousAt (fun t => AxialCross.height N (A t) (B t) (C t) (D t)) τ :=
  ((continuous_scalarTriple (hB.sub hA) (hD.sub hC) (hC.sub hA)).continuousAt.div
    (AxialCross.continuous_determinant N hA hB hC hD).continuousAt hδ).neg

def SegmentsProjectDisjoint (π : Point3 → Point3) (A B C D : Point3) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, π (edgePoint A B s) ≠ π (edgePoint C D t)

/-- Disjointness of the projected closed segments persists, including when
their supporting lines happen to be parallel at the center configuration. -/
theorem eventually_segmentsProjectDisjoint {π : Point3 → Point3} (hπ : Continuous π)
    {A B C D : T → Point3} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) {τ : T}
    (hd : SegmentsProjectDisjoint π (A τ) (B τ) (C τ) (D τ)) :
    ∀ᶠ x in 𝓝 τ, SegmentsProjectDisjoint π (A x) (B x) (C x) (D x) := by
  let U := Icc (0 : ℝ) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let X := T × (U × U)
  let f : X → Point3 := fun x => π (edgePoint (A x.1) (B x.1) x.2.1.val)
  let g : X → Point3 := fun x => π (edgePoint (C x.1) (D x.1) x.2.2.val)
  have hf : Continuous f := hπ.comp (continuous_edgePoint (hA.comp continuous_fst)
    (hB.comp continuous_fst) (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hg : Continuous g := hπ.comp (continuous_edgePoint (hC.comp continuous_fst)
    (hD.comp continuous_fst) (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hc := isClosedMap_fst_of_compactSpace _ (isClosed_eq hf hg)
  have hn : τ ∈ (Prod.fst '' {x : X | f x = g x})ᶜ := by
    rintro ⟨⟨_,s,t⟩,he,rfl⟩
    exact hd s.val s.property t.val t.property he
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with x hx
  intro s hs t ht he
  exact hx ⟨(x,⟨s,hs⟩,⟨t,ht⟩),he,rfl⟩

/-- The Boolean sign of a nonzero continuous scalar is locally constant. -/
theorem eventually_positive_bit {f : T → ℝ} {τ : T} (hf : ContinuousAt f τ) (hn : f τ ≠ 0) :
    ∀ᶠ x in 𝓝 τ, decide (0 < f x) = decide (0 < f τ) := by
  rcases lt_or_gt_of_ne hn with h | h
  · filter_upwards [hf (Iio_mem_nhds h)] with x hx
    have hn : ¬ 0 < f x := not_lt.mpr (show f x ≤ 0 from hx.le)
    simp [hn,not_lt.mpr h.le]
  · filter_upwards [hf (Ioi_mem_nhds h)] with x hx
    simp [show 0 < f x from hx,h]

end
end KnotRemanence
