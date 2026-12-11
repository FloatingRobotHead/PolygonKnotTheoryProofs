import Intrexagon.FixedReturn.RetainedFamily
import Intrexagon.FixedReturn.GraphFamilyMotion
import Intrexagon.FixedReturn.OrderedSweep

/-!
# Genuine local ambient motion of the original ordered stages

At a parameter without a proper chord-return collision, the complete active
height graph avoids the fixed return.  Endpoint intersections are excluded
by contact-freeness of the original return and the private ball.  Compact
clearance then gives actual nearby ambient isotopies, fixing every retained
point and the same return.  Neighborhoods are relative to the active source
window, including at its endpoints.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

/-- A relative ambient motion also carries the union with any subset of
its fixed set, while fixing that subset pointwise. -/
theorem relative_isotopy_union_fixed {P R S T : Set Space}
    (motion : AmbientIsotopicFixing P S T) (fixed : R ⊆ P) :
    AmbientIsotopicFixing R (R ∪ S) (R ∪ T) := by
  obtain ⟨H, forward, inverse, start, fixes, finish⟩ := motion
  have imageR : H 1 '' R = R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [fixes 1 x (fixed hx)] using hx
    · intro hy
      exact ⟨y, hy, fixes 1 y (fixed hy)⟩
  exact ⟨H, forward, inverse, start, fun t x hx => fixes t x (fixed hx),
    by rw [image_union, imageR, finish]⟩

/-- No proper collision means no closed-chord intersection either.  The
original endpoints cannot hit AF, and A,F lie outside the private ball
containing the active chord. This also covers the zero cut. -/
theorem chord_return_disjoint_of_no_collision
    (K : AnalyticKnot) {a c d e f ρ : ℝ} (hd : d ∈ Icc c e)
    (ac : a < c) (ef : e < f) (short : f < a+1) (regular : ¬contact K a f)
    (o : Space) (near : ∀ t ∈ Icc c e, K.curve t ∈ ball o ρ)
    (farA : ρ ≤ dist (K.curve a) o) (farF : ρ ≤ dist (K.curve f) o)
    (nohit : ¬ChordReturnCollision K a c f d) :
    Disjoint (chordTrace K.curve c d) (chordTrace K.curve a f) := by
  have original_clear := original_interval_misses_regular_return K ac ef short regular
  have c_mem : c ∈ Icc c e := left_mem_Icc.mpr (hd.1.trans hd.2)
  apply disjoint_left.mpr
  rintro y ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
  have hit : edge (K.curve c) (K.curve d) u = edge (K.curve a) (K.curve f) v :=
    eu.trans ev.symm
  have inside : edge (K.curve c) (K.curve d) u ∈ ball o ρ :=
    convex_ball o ρ (near c c_mem) (near d hd)
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have u0 : u ≠ 0 := by
    intro eq
    have ec : K.curve c = edge (K.curve a) (K.curve f) v := by
      simpa only [eq, edge, sub_zero, one_smul, zero_smul, add_zero] using hit
    exact disjoint_left.mp original_clear ⟨c, c_mem, rfl⟩ ⟨v, hv, ec.symm⟩
  have u1 : u ≠ 1 := by
    intro eq
    have ed : K.curve d = edge (K.curve a) (K.curve f) v := by
      simpa only [eq, edge, sub_self, zero_smul, one_smul, zero_add] using hit
    exact disjoint_left.mp original_clear ⟨d, hd, rfl⟩ ⟨v, hv, ed.symm⟩
  have v0 : v ≠ 0 := by
    intro eq
    have ea : edge (K.curve c) (K.curve d) u = K.curve a := by
      simpa only [eq, edge, sub_zero, one_smul, zero_smul, add_zero] using hit
    rw [ea] at inside
    exact not_lt_of_ge farA inside
  have v1 : v ≠ 1 := by
    intro eq
    have ef : edge (K.curve c) (K.curve d) u = K.curve f := by
      simpa only [eq, edge, sub_self, zero_smul, one_smul, zero_add] using hit
    rw [ef] at inside
    exact not_lt_of_ge farF inside
  exact nohit ⟨u, ⟨lt_of_le_of_ne hu.1 u0.symm, lt_of_le_of_ne hu.2 u1⟩,
    v, ⟨lt_of_le_of_ne hv.1 v0.symm, lt_of_le_of_ne hv.2 v1⟩, hit⟩

namespace HeightCoordinates

/-- The original-source endpoint family, indexed along its fixed height
interval. This form is suitable for the ambient graph motion theorem. -/
def heightFamily {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r : ℝ}
    (H : HeightCoordinates K p l r) (c e : ℝ)
    (d : Icc c e) (x : Icc (p (K.curve c)) (p (K.curve e))) : Space :=
  advancingChord H.graph (p (K.curve c)) (p (K.curve d)) x

theorem heightFamily_joint_continuous
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (nonzero : p (deriv K.curve c) ≠ 0) :
    Continuous (fun z : Icc c e × Icc (p (K.curve c)) (p (K.curve e)) =>
      H.heightFamily c e z.1 z.2) := by
  have cmem := Ioo_subset_Icc_self hc
  let h (d : Icc c e) : Icc (p (K.curve c)) (p (K.curve e)) :=
    ⟨p (K.curve d), H.increasing.monotoneOn cmem ((Icc_subset_Icc cmem.1 he.2) d.property)
      d.property.1,
      H.increasing.monotoneOn ((Icc_subset_Icc cmem.1 he.2) d.property) he d.property.2⟩
  have continuousH : Continuous h :=
    ((p.continuous.comp K.analytic.continuous).comp continuous_subtype_val).subtype_mk _
  have joint := advancingChord_joint_continuous (c := p (K.curve c)) (e := p (K.curve e))
    H.continuous_graph.continuousOn (H.graph_hasDerivAt hc nonzero).differentiableAt
  exact joint.comp ((continuousH.comp continuous_fst).prodMk continuous_snd)

theorem heightFamily_height
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (d : Icc c e) (x : Icc (p (K.curve c)) (p (K.curve e))) :
    p (H.heightFamily c e d x) = x := by
  have dmem := (Icc_subset_Icc hc.1 he.2) d.property
  exact advancingChord_height H.graph p
    (H.increasing.monotoneOn hc dmem d.property.1)
    (H.increasing.monotoneOn dmem he d.property.2) x.property
    (fun y hy => H.graph_height ⟨
      (H.increasing.monotoneOn (left_mem_Icc.mpr H.order.le) hc hc.1).trans hy.1,
      hy.2.trans (H.increasing.monotoneOn he (right_mem_Icc.mpr H.order.le) he.2)⟩)

theorem heightFamily_endpoints
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (ce : c ≤ e) (d : Icc c e) :
    H.heightFamily c e d ⟨p (K.curve c), left_mem_Icc.mpr (H.increasing.monotoneOn hc he ce)⟩ =
      K.curve c ∧
    H.heightFamily c e d ⟨p (K.curve e), right_mem_Icc.mpr (H.increasing.monotoneOn hc he ce)⟩ =
      K.curve e := by
  have ends := advancingChord_endpoints H.graph (c := p (K.curve c))
    (H.increasing.monotoneOn ((Icc_subset_Icc hc.1 he.2) d.property) he d.property.2)
  simpa only [heightFamily, Function.comp_apply, H.graph_at hc, H.graph_at he] using ends

theorem heightFamily_range
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (d : Icc c e) : range (H.heightFamily c e d) =
      chordTrace K.curve c d ∪ K.curve '' Icc (d : ℝ) e := by
  have dmem := (Icc_subset_Icc hc.1 he.2) d.property
  have image : range (H.heightFamily c e d) =
      advancingChord H.graph (p (K.curve c)) (p (K.curve d)) ''
        Icc (p (K.curve c)) (p (K.curve e)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have advanceImage := advancingChord_image H.graph
    (H.increasing.monotoneOn hc dmem d.property.1)
    (H.increasing.monotoneOn dmem he d.property.2)
  simp only [Function.comp_apply] at advanceImage
  rw [image, advanceImage,
    H.graph_at hc, H.graph_at dmem, H.graph_image dmem he d.property.2]
  rfl

/-- Actual nearby ambient motions of a complete retained trace. All retained
points, including the fixed return, are protected. The only excluded
parameters are proper intersections of the active chord with that return. -/
theorem regular_retained_motion
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r a c d e f ρ : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) (nonzero : p (deriv K.curve c) ≠ 0)
    (ac : a < c) (ef : e < f) (short : f < a+1) (regular : ¬contact K a f)
    (o : Space) (near : ∀ t ∈ Icc c e, K.curve t ∈ ball o ρ)
    (farA : ρ ≤ dist (K.curve a) o) (farF : ρ ≤ dist (K.curve f) o)
    (S : Set Space)
    (safe : ∀ x ∈ S, x ∈ chordTrace K.curve a f ∨
      ρ ≤ dist x o ∨ p x ≤ p (K.curve c) ∨ p (K.curve e) ≤ p x)
    (nohit : ¬ChordReturnCollision K a c f d) :
    ∀ᶠ s in 𝓝[Icc c e] d,
      AmbientIsotopicFixing S
        (S ∪ (chordTrace K.curve c d ∪ K.curve '' Icc d e))
        (S ∪ (chordTrace K.curve c s ∪ K.curve '' Icc s e)) := by
  have cmem := Ioo_subset_Icc_self hc
  have ce := hd.1.trans hd.2
  let D : Icc c e := ⟨d, hd⟩
  let R : Set Space := (ball o ρ)ᶜ ∪ chordTrace K.curve a f
  have closedR : IsClosed R := isOpen_ball.isClosed_compl.union
    (compact_chordTrace K.curve a f).isClosed
  have chord_clear := chord_return_disjoint_of_no_collision K hd ac ef short regular
    o near farA farF nohit
  have suffix_clear := original_interval_misses_regular_return K (ac.trans_le hd.1) ef short regular
  change Disjoint (K.curve '' Icc d e) (chordTrace K.curve a f) at suffix_clear
  have total_clear : Disjoint (range (H.heightFamily c e D)) (chordTrace K.curve a f) := by
    rw [H.heightFamily_range cmem he D]
    exact chord_clear.union_left suffix_clear
  have clear (x : Icc (p (K.curve c)) (p (K.curve e))) : H.heightFamily c e D x ∉ R := by
    intro hit
    rcases hit with outside | onReturn
    · have hmem := mem_range_self x (f := H.heightFamily c e D)
      rw [H.heightFamily_range cmem he D] at hmem
      have active : H.heightFamily c e D x ∈ H.advance c d '' Icc c e := by
        rw [H.advance_image cmem he hd]
        exact hmem
      obtain ⟨t, ht, eq⟩ := active
      exact outside (eq ▸ H.advance_mem_ball cmem he hd ht o near)
    · exact disjoint_left.mp total_clear (mem_range_self x) onReturn
  have motions := height_graphs_nearby_ambient (H.increasing.monotoneOn cmem he ce) p
    (H.heightFamily c e) D (H.heightFamily_joint_continuous hc he nonzero)
    (H.heightFamily_height cmem he)
    (fun s => ⟨(H.heightFamily_endpoints cmem he ce s).1.trans
        (H.heightFamily_endpoints cmem he ce D).1.symm,
      (H.heightFamily_endpoints cmem he ce s).2.trans
        (H.heightFamily_endpoints cmem he ce D).2.symm⟩)
    R closedR clear
  have fixed : S ⊆ R ∪ {x : Space | p x ≤ p (K.curve c) ∨ p (K.curve e) ≤ p x} := by
    intro x hx
    rcases safe x hx with onReturn | far | low | high
    · exact .inl (.inr onReturn)
    · exact .inl (.inl (not_lt.mpr far))
    · exact .inr (.inl low)
    · exact .inr (.inr high)
  have result : ∀ᶠ s : Icc c e in 𝓝 D,
      AmbientIsotopicFixing S
        (S ∪ (chordTrace K.curve c d ∪ K.curve '' Icc d e))
        (S ∪ (chordTrace K.curve c s ∪ K.curve '' Icc (s : ℝ) e)) := by
    filter_upwards [motions] with s move
    have joined := relative_isotopy_union_fixed move fixed
    simpa only [H.heightFamily_range cmem he D, H.heightFamily_range cmem he s] using joined
  rw [← map_nhds_subtype_val D]
  exact result

end HeightCoordinates

/-- Concrete geometry for one original ordered source window. The fields
are inequalities and set containment conditions on the original curve and
the earlier retained edits. There is no assumed ambient motion or assumed
continuity of the edited family. -/
structure PrivateStageGeometry (K : AnalyticKnot) {a f : ℝ} {n : ℕ}
    (W : OrderedWindows a f n) (i : Fin n) where
  height : Space →L[ℝ] ℝ
  sourceLeft : ℝ
  sourceRight : ℝ
  source_order : sourceLeft < sourceRight
  height_increasing : StrictMonoOn (height ∘ K.curve) (Icc sourceLeft sourceRight)
  cut_interior : W.left i ∈ Ioo sourceLeft sourceRight
  window_end : W.right i ∈ Icc sourceLeft sourceRight
  derivative_nonzero : height (deriv K.curve (W.left i)) ≠ 0
  center : Space
  radius : ℝ
  original_inside : ∀ t ∈ Icc (W.left i) (W.right i), K.curve t ∈ ball center radius
  return_left_outside : radius ≤ dist (K.curve a) center
  return_right_outside : radius ≤ dist (K.curve f) center
  retained_safe : ∀ x ∈ W.fixedTrace K.curve i, x ∈ chordTrace K.curve a f ∨
    radius ≤ dist x center ∨ height x ≤ height (K.curve (W.left i)) ∨
      height (K.curve (W.right i)) ≤ height x

namespace OrderedWindows

/-- The concrete local-motion input for the finite ordered event selection.
It is derived from private geometry and central noncollision, rather than
assumed for the stage family. -/
theorem regular_stage_motion
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n) (i : Fin n)
    {p : Space →L[ℝ] ℝ} {l r d ρ : ℝ} (H : HeightCoordinates K p l r)
    (hl : W.left i ∈ Ioo l r) (hr : W.right i ∈ Icc l r)
    (hd : d ∈ Icc (W.left i) (W.right i))
    (nonzero : p (deriv K.curve (W.left i)) ≠ 0)
    (short : f < a+1) (regular : ¬contact K a f)
    (o : Space) (near : ∀ t ∈ Icc (W.left i) (W.right i), K.curve t ∈ ball o ρ)
    (farA : ρ ≤ dist (K.curve a) o) (farF : ρ ≤ dist (K.curve f) o)
    (safe : ∀ x ∈ W.fixedTrace K.curve i, x ∈ chordTrace K.curve a f ∨
      ρ ≤ dist x o ∨ p x ≤ p (K.curve (W.left i)) ∨ p (K.curve (W.right i)) ≤ p x)
    (noevent : d ∉ W.stageEvents K i) :
    ∀ᶠ s in 𝓝[Icc (W.left i) (W.right i)] d,
      AmbientIsotopicFixing (W.fixedTrace K.curve i)
        (W.stageTrace K.curve i d) (W.stageTrace K.curve i s) := by
  have nohit : ¬ChordReturnCollision K a (W.left i) f d := fun hit => noevent ⟨hd, hit⟩
  have motions := H.regular_retained_motion hl hr hd nonzero (W.order i).1 (W.order i).2.2
    short regular o near farA farF (W.fixedTrace K.curve i) safe nohit
  filter_upwards [motions, self_mem_nhdsWithin] with s move hs
  simpa only [W.stageTrace_decomposition K.curve i hd, W.stageTrace_decomposition K.curve i hs]
    using move

/-- The local motion follows from the primitive private-stage data. In
particular the height inverse used in the proof is constructed here. -/
theorem regular_stage_motion_of_private_geometry
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n) (i : Fin n)
    (G : PrivateStageGeometry K W i) {d : ℝ}
    (hd : d ∈ Icc (W.left i) (W.right i)) (short : f < a+1) (regular : ¬contact K a f)
    (noevent : d ∉ W.stageEvents K i) :
    ∀ᶠ s in 𝓝[Icc (W.left i) (W.right i)] d,
      AmbientIsotopicFixing (W.fixedTrace K.curve i)
        (W.stageTrace K.curve i d) (W.stageTrace K.curve i s) := by
  let H := heightCoordinates K G.height G.source_order G.height_increasing
  exact W.regular_stage_motion i H G.cut_interior G.window_end hd G.derivative_nonzero
    short regular G.center G.original_inside G.return_left_outside G.return_right_outside
    G.retained_safe noevent

/-- Geometric private stages and opposite endpoint knot statuses force an
isolated ordinary collision in the actual original family. The local
ambient-motion premise of finite event selection is discharged by the
constructed height inverse and compact graph clearance. -/
theorem exists_ordinary_change_of_private_stages
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (short : f < a+1)
    (geometry : ∀ i : Fin n, PrivateStageGeometry K W i)
    (planes : ∀ _i : Fin n, AnchoredGoodCut K a f)
    (hits : ∀ i, (planes i).normal (K.curve (W.left i)) = (planes i).level)
    (finished : ∀ i, ¬ChordReturnCollision K a (W.left i) f (W.right i))
    (opposite : (IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
      (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n))) :
    ∃ (i : Fin n) (d : ℝ), d ∈ W.stageEvents K i ∧
      OriginalArcCut K a (W.left i) d f (planes i) ∧
      ∃ p q, W.left i < p ∧ p < d ∧ d < q ∧ q < W.right i ∧
        (∀ s ∈ Ioo p q, s ∈ W.stageEvents K i ↔ s = d) ∧
        (((∀ s ∈ Ioo p d, IsUnknot (W.stageTrace K.curve i s)) ∧
          (∀ s ∈ Ioo d q, ¬IsUnknot (W.stageTrace K.curve i s))) ∨
         ((∀ s ∈ Ioo p d, ¬IsUnknot (W.stageTrace K.curve i s)) ∧
          (∀ s ∈ Ioo d q, IsUnknot (W.stageTrace K.curve i s)))) := by
  apply W.exists_ordinary_change K short planes hits finished
  · intro i d hd noevent
    have regular := (planes i).no_original_return_contact
      ((W.order i).1.trans ((W.order i).2.1.trans (W.order i).2.2)) short
    exact (W.regular_stage_motion_of_private_geometry i (geometry i) hd short regular noevent).mono
      fun _ h => h.forget
  · exact opposite

end OrderedWindows
end
end Trefoil.FixedReturn
