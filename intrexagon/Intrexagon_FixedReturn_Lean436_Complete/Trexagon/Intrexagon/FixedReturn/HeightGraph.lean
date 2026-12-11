import Intrexagon.FixedReturn.AdvancingChord
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Height coordinates for an original analytic source window

A strictly increasing linear height has a continuous inverse on a closed
source window.  Extend that inverse by clipping at the window boundaries.
At an interior source point with nonzero height derivative the extended
inverse is differentiable, by the local inverse derivative theorem.

The larger source window matters: the first endpoint of an advancing cut is
interior to it, so clipping does not introduce a corner at that endpoint.
-/

namespace Trefoil.FixedReturn
open Set Filter
open scoped Topology
noncomputable section

/-- A constructed inverse of the original height on a closed source window.
The inverse is extended continuously to all real heights by clipping. -/
structure HeightCoordinates (K : AnalyticKnot) (p : Space →L[ℝ] ℝ) (l r : ℝ) where
  order : l < r
  increasing : StrictMonoOn (p ∘ K.curve) (Icc l r)
  inverse : ℝ → ℝ
  continuous_inverse : Continuous inverse
  inverse_mem : ∀ x, inverse x ∈ Icc l r
  source_inverse : ∀ t ∈ Icc l r, inverse (p (K.curve t)) = t
  height_inverse : ∀ x ∈ Icc (p (K.curve l)) (p (K.curve r)),
    p (K.curve (inverse x)) = x

/-- Construct height coordinates from the actual original curve and a strict
height order. No parameterization or family continuity is assumed. -/
def heightCoordinates (K : AnalyticKnot) (p : Space →L[ℝ] ℝ) {l r : ℝ}
    (order : l < r) (mono : StrictMonoOn (p ∘ K.curve) (Icc l r)) :
    HeightCoordinates K p l r := by
  let h : ℝ → ℝ := p ∘ K.curve
  have continuous_h : Continuous h := p.continuous.comp K.analytic.continuous
  have hl : l ∈ Icc l r := left_mem_Icc.mpr order.le
  have hr : r ∈ Icc l r := right_mem_Icc.mpr order.le
  have gap : h l < h r := mono hl hr order
  let height (t : Icc l r) : Icc (h l) (h r) :=
    ⟨h t, mono.monotoneOn hl t.property t.property.1,
      mono.monotoneOn t.property hr t.property.2⟩
  have surjective : Function.Surjective height := by
    intro x
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc order.le continuous_h.continuousOn x.property
    exact ⟨⟨t, ht⟩, Subtype.ext eq⟩
  let equiv := Equiv.ofBijective height
    ⟨fun t u eq => Subtype.ext (mono.injOn t.property u.property (congrArg Subtype.val eq)),
      surjective⟩
  have continuous_equiv : Continuous equiv :=
    (continuous_h.comp continuous_subtype_val).subtype_mk _
  let homeo := continuous_equiv.homeoOfEquivCompactToT2
  let clip := projIcc (h l) (h r) gap.le
  let inverse (x : ℝ) : ℝ := (homeo.symm (clip x)).val
  have inverse_continuous : Continuous inverse :=
    continuous_subtype_val.comp (homeo.symm.continuous.comp continuous_projIcc)
  refine ⟨order, mono, inverse, inverse_continuous, fun x => (homeo.symm (clip x)).property,
    ?_, ?_⟩
  · intro t ht
    have hmem : h t ∈ Icc (h l) (h r) := (height ⟨t, ht⟩).property
    change (homeo.symm (clip (homeo ⟨t, ht⟩).val)).val = t
    rw [show clip (homeo ⟨t, ht⟩).val = homeo ⟨t, ht⟩ from projIcc_val _ _,
      homeo.symm_apply_apply]
  · intro x hx
    have eq := congrArg Subtype.val (homeo.apply_symm_apply (clip x))
    change h (inverse x) = x
    exact eq.trans (congrArg Subtype.val (projIcc_of_mem gap.le hx))

namespace HeightCoordinates

/-- The original curve parameterized by its linear height. -/
def graph {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r : ℝ}
    (H : HeightCoordinates K p l r) : ℝ → Space := K.curve ∘ H.inverse

theorem continuous_graph {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r : ℝ}
    (H : HeightCoordinates K p l r) : Continuous H.graph :=
  K.analytic.continuous.comp H.continuous_inverse

theorem graph_at {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r t : ℝ}
    (H : HeightCoordinates K p l r) (ht : t ∈ Icc l r) :
    H.graph (p (K.curve t)) = K.curve t := by
  simp only [graph, Function.comp_apply, H.source_inverse t ht]

theorem graph_height {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r x : ℝ}
    (H : HeightCoordinates K p l r)
    (hx : x ∈ Icc (p (K.curve l)) (p (K.curve r))) : p (H.graph x) = x :=
  H.height_inverse x hx

theorem inverse_hasDerivAt {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r t : ℝ}
    (H : HeightCoordinates K p l r) (ht : t ∈ Ioo l r)
    (nonzero : p (deriv K.curve t) ≠ 0) :
    HasDerivAt H.inverse (p (deriv K.curve t))⁻¹ (p (K.curve t)) := by
  have source : H.inverse (p (K.curve t)) = t :=
    H.source_inverse t (Ioo_subset_Icc_self ht)
  have derivative : HasDerivAt (p ∘ K.curve) (p (deriv K.curve t)) t :=
    p.hasFDerivAt.comp_hasDerivAt t (K.analytic t trivial).differentiableAt.hasDerivAt
  have inside : p (K.curve t) ∈ Ioo (p (K.curve l)) (p (K.curve r)) :=
    ⟨H.increasing (left_mem_Icc.mpr H.order.le) (Ioo_subset_Icc_self ht) ht.1,
      H.increasing (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr H.order.le) ht.2⟩
  have inverse_near : ∀ᶠ x in 𝓝 (p (K.curve t)), (p ∘ K.curve) (H.inverse x) = x := by
    filter_upwards [isOpen_Ioo.mem_nhds inside] with x hx
    exact H.height_inverse x (Ioo_subset_Icc_self hx)
  have derivative' : HasDerivAt (p ∘ K.curve) (p (deriv K.curve t))
      (H.inverse (p (K.curve t))) := by simpa only [source] using derivative
  exact derivative'.of_local_left_inverse H.continuous_inverse.continuousAt nonzero inverse_near

theorem graph_hasDerivAt {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r t : ℝ}
    (H : HeightCoordinates K p l r) (ht : t ∈ Ioo l r)
    (nonzero : p (deriv K.curve t) ≠ 0) :
    HasDerivAt H.graph ((p (deriv K.curve t))⁻¹ • deriv K.curve t) (p (K.curve t)) := by
  exact (K.analytic t trivial).differentiableAt.hasDerivAt.scomp_of_eq
    (p (K.curve t)) (H.inverse_hasDerivAt ht nonzero)
    (H.source_inverse t (Ioo_subset_Icc_self ht)).symm

theorem height_image {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r u v : ℝ}
    (H : HeightCoordinates K p l r) (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) (uv : u ≤ v) :
    (p ∘ K.curve) '' Icc u v = Icc (p (K.curve u)) (p (K.curve v)) :=
  (p.continuous.comp K.analytic.continuous).continuousOn.image_Icc_of_monotoneOn uv
    (H.increasing.monotoneOn.mono (Icc_subset_Icc hu.1 hv.2))

theorem graph_image {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r u v : ℝ}
    (H : HeightCoordinates K p l r) (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) (uv : u ≤ v) :
    H.graph '' Icc (p (K.curve u)) (p (K.curve v)) = K.curve '' Icc u v := by
  rw [← H.height_image hu hv uv, image_image]
  exact image_congr (fun t ht => H.graph_at ((Icc_subset_Icc hu.1 hv.2) ht))

/-- The active chord family with both variables in original source coordinates. -/
def advance {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r : ℝ}
    (H : HeightCoordinates K p l r) (c d t : ℝ) : Space :=
  advancingChord H.graph (p (K.curve c)) (p (K.curve d)) (p (K.curve t))

theorem advance_height {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e t : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) (ht : t ∈ Icc c e) : p (H.advance c d t) = p (K.curve t) := by
  have sub : Icc c e ⊆ Icc l r := Icc_subset_Icc hc.1 he.2
  have cd := H.increasing.monotoneOn hc (sub hd) hd.1
  have de := H.increasing.monotoneOn (sub hd) he hd.2
  have ct := H.increasing.monotoneOn hc (sub ht) ht.1
  have te := H.increasing.monotoneOn (sub ht) he ht.2
  exact advancingChord_height H.graph p cd de ⟨ct, te⟩
    (fun x hx => H.graph_height ⟨
      (H.increasing.monotoneOn (left_mem_Icc.mpr H.order.le) hc hc.1).trans hx.1,
      hx.2.trans (H.increasing.monotoneOn he (right_mem_Icc.mpr H.order.le) he.2)⟩)

theorem advance_injOn {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) : InjOn (H.advance c d) (Icc c e) := by
  intro s hs t ht eq
  apply H.increasing.injOn ((Icc_subset_Icc hc.1 he.2) hs) ((Icc_subset_Icc hc.1 he.2) ht)
  have heights := congrArg p eq
  simpa only [H.advance_height hc he hd hs, H.advance_height hc he hd ht, Function.comp_apply]
    using heights

theorem advance_zero_cut {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c t : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (ht : t ∈ Icc l r) (ct : c ≤ t) :
    H.advance c c t = K.curve t := by
  have height_ct : p (K.curve c) ≤ p (K.curve t) := H.increasing.monotoneOn hc ht ct
  rw [advance, advancingChord_zero_cut H.graph height_ct]
  exact H.graph_at ht

theorem advance_endpoints {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (hd : d ∈ Icc l r)
    (he : e ∈ Icc l r) (de : d ≤ e) :
    H.advance c d c = K.curve c ∧ H.advance c d e = K.curve e := by
  have height_de : p (K.curve d) ≤ p (K.curve e) := H.increasing.monotoneOn hd he de
  have ends := advancingChord_endpoints H.graph (c := p (K.curve c)) height_de
  simpa only [advance, H.graph_at hc, H.graph_at he] using ends

theorem advance_image {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (he : e ∈ Icc l r)
    (hd : d ∈ Icc c e) :
    H.advance c d '' Icc c e =
      edge (K.curve c) (K.curve d) '' Icc (0 : ℝ) 1 ∪ K.curve '' Icc d e := by
  have dmem : d ∈ Icc l r := (Icc_subset_Icc hc.1 he.2) hd
  calc
    _ = advancingChord H.graph (p (K.curve c)) (p (K.curve d)) ''
        ((p ∘ K.curve) '' Icc c e) := by rw [image_image]; rfl
    _ = advancingChord H.graph (p (K.curve c)) (p (K.curve d)) ''
        Icc (p (K.curve c)) (p (K.curve e)) := by rw [H.height_image hc he (hd.1.trans hd.2)]
    _ = edge (H.graph (p (K.curve c))) (H.graph (p (K.curve d))) '' Icc (0 : ℝ) 1 ∪
        H.graph '' Icc (p (K.curve d)) (p (K.curve e)) :=
      advancingChord_image H.graph (H.increasing.monotoneOn hc dmem hd.1)
        (H.increasing.monotoneOn dmem he hd.2)
    _ = _ := by rw [H.graph_at hc, H.graph_at dmem, H.graph_image dmem he hd.2]

/-- Joint continuity after returning both the moving endpoint and the source
variable to their original source coordinates. The zero cut is included. -/
theorem advance_joint_continuous {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c e : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Ioo l r) (he : e ∈ Icc l r)
    (_ce : c ≤ e) (nonzero : p (deriv K.curve c) ≠ 0) :
    Continuous (fun z : Icc c e × Icc c e => H.advance c z.1 z.2) := by
  have c_mem : c ∈ Icc l r := Ioo_subset_Icc_self hc
  have sub : Icc c e ⊆ Icc l r := Icc_subset_Icc c_mem.1 he.2
  let height (t : Icc c e) : Icc (p (K.curve c)) (p (K.curve e)) :=
    ⟨p (K.curve t), H.increasing.monotoneOn c_mem (sub t.property) t.property.1,
      H.increasing.monotoneOn (sub t.property) he t.property.2⟩
  have ch : Continuous height :=
    ((p.continuous.comp K.analytic.continuous).comp continuous_subtype_val).subtype_mk _
  have joint := advancingChord_joint_continuous (c := p (K.curve c)) (e := p (K.curve e))
    H.continuous_graph.continuousOn
    (H.graph_hasDerivAt hc nonzero).differentiableAt
  exact joint.comp ((ch.comp continuous_fst).prodMk (ch.comp continuous_snd))

end HeightCoordinates
end
end Trefoil.FixedReturn
