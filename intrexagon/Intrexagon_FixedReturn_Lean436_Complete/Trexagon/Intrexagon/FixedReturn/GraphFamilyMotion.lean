import Trefoil.FiberTrackMotion
import Mathlib.Topology.LocallyConstant.Basic

namespace Trefoil.FixedReturn
open Set Filter Metric
open scoped Topology
noncomputable section

theorem relative_isotopy_symm {R S T : Set Space}
    (h : AmbientIsotopicFixing R S T) : AmbientIsotopicFixing R T S := by
  obtain ⟨H, forward, inverse, start, fixed, finish⟩ := h
  refine ⟨fun t => (H t).symm, inverse, forward, ?_, ?_, ?_⟩
  · intro x
    apply (H 0).injective
    simpa using (start x).symm
  · intro t x hx
    apply (H t).injective
    rw [Homeomorph.apply_symm_apply, fixed t x hx]
  · rw [← finish, image_image]
    simp

/-- A graph sufficiently close to a fixed height graph is carried to it by a
relative ambient isotopy.  Only the central graph must avoid the closed set;
compactness supplies clearance for the straight displacement tracks. -/
theorem height_graphs_nearby_ambient {D : Type*} [TopologicalSpace D]
    {c e : ℝ} (order : c ≤ e) (p : Space →L[ℝ] ℝ)
    (F : D → Icc c e → Space) (t : D)
    (continuousF : Continuous (fun z : D × Icc c e => F z.1 z.2))
    (height : ∀ s x, p (F s x) = (x : ℝ))
    (ends : ∀ s,
      F s ⟨c, left_mem_Icc.mpr order⟩ = F t ⟨c, left_mem_Icc.mpr order⟩ ∧
      F s ⟨e, right_mem_Icc.mpr order⟩ = F t ⟨e, right_mem_Icc.mpr order⟩)
    (R : Set Space) (closedR : IsClosed R) (clear : ∀ x, F t x ∉ R) :
    ∀ᶠ s in 𝓝 t,
      AmbientIsotopicFixing (R ∪ {y : Space | p y ≤ c ∨ e ≤ p y})
        (range (F t)) (range (F s)) := by
  let fixedSet := R ∪ {y : Space | p y ≤ c ∨ e ≤ p y}
  have cont (t : D) : Continuous (F t) :=
    continuousF.comp (continuous_const.prodMk continuous_id)
  have compactT : IsCompact (range (F t)) := isCompact_range (cont t)
  have disjointT : Disjoint (range (F t)) R := by
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ hx
    exact clear x hx
  obtain ⟨δ, positive, gap⟩ := Metric.exists_pos_forall_lt_edist compactT closedR disjointT
  have dp : 0 < (δ : ℝ) := positive
  have near : ∀ᶠ s in 𝓝 t, ∀ x : Icc c e, dist (F s x) (F t x) < δ := by
    have cd : Continuous (fun z : D × Icc c e => dist (F z.1 z.2) (F t z.2)) :=
      continuousF.dist ((cont t).comp continuous_snd)
    have all := (isCompact_univ : IsCompact (univ : Set (Icc c e))).eventually_forall_of_forall_eventually
      (x₀ := t) (P := fun s x => dist (F s x) (F t x) < (δ : ℝ))
      (fun x _ => cd.continuousAt.eventually_lt_const (by simpa using dp))
    simpa only [mem_univ, forall_const] using all
  filter_upwards [near] with s close
  let clip := projIcc c e order
  have cc : Continuous clip := (LipschitzWith.projIcc order).continuous
  let D : C(ℝ, Space) :=
    ⟨fun h => F s (clip h) - F t (clip h), ((cont s).comp cc).sub ((cont t).comp cc)⟩
  have horizontal (h : ℝ) : p (D h) = 0 := by
    simp [D, map_sub, height]
  have bound (h : ℝ) : ‖D h‖ ≤ δ := by
    simpa only [D, ContinuousMap.coe_mk, ← dist_eq_norm] using (close (clip h)).le
  let track (z : Time × Icc c e) := F t z.2 + z.1.val • (F s z.2 - F t z.2)
  let S := range track
  have compactS : IsCompact S := isCompact_range (by
    dsimp [track]
    exact ((cont t).comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (((cont s).comp continuous_snd).sub ((cont t).comp continuous_snd))))
  have trackClose (u : Time) (x : Icc c e) : dist (track (u, x)) (F t x) < δ := by
    change dist (F t x + u.val • (F s x - F t x)) (F t x) < _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg u.property.1,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left (dist_nonneg) u.property.2).trans_lt (close x)
  have disjointS : Disjoint S R := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨u, x⟩, rfl⟩ hr
    have separated := gap (F t x) (mem_range_self x) (track (u, x)) hr
    rw [edist_nndist, ENNReal.coe_lt_coe] at separated
    have distance : (δ : ℝ) < dist (F t x) (track (u, x)) := separated
    exact (not_lt_of_ge (trackClose u x).le) (by simpa [dist_comm] using distance)
  obtain ⟨H, forward, inverse, start, fixed, acts⟩ :=
    Cap.fiber_tracks_relative p D horizontal bound compactS closedR disjointS
  have displacementAt (x : Icc c e) : D (p (F t x)) = F s x - F t x := by
    simp [D, height, clip, projIcc_val]
  have endpointZero (h : ℝ) (outside : h ≤ c ∨ e ≤ h) : D h = 0 := by
    rcases outside with low | high
    · have cl : clip h = ⟨c, left_mem_Icc.mpr order⟩ := projIcc_of_le_left order low
      simp only [D, ContinuousMap.coe_mk, cl, (ends s).1, sub_self]
    · have ch : clip h = ⟨e, right_mem_Icc.mpr order⟩ := projIcc_of_right_le order high
      simp only [D, ContinuousMap.coe_mk, ch, (ends s).2, sub_self]
  have finish (x : Icc c e) : H 1 (F t x) = F s x := by
    have full : ∀ u ∈ Icc (0 : ℝ) 1, F t x + u • D (p (F t x)) ∈ S := by
      intro u hu
      rw [displacementAt]
      exact ⟨(⟨u, hu⟩, x), rfl⟩
    simpa only [displacementAt, Set.Icc.coe_one, one_smul, add_sub_cancel] using acts (F t x) full 1
  refine ⟨H, forward, inverse, start, ?_, ?_⟩
  · intro u x hx
    rcases hx with hr | outside
    · exact fixed u x (.inl hr)
    · exact fixed u x (.inr (endpointZero (p x) outside))
  · rw [← range_comp]
    have eqFunctions : (H 1) ∘ F t = F s := funext finish
    rw [eqFunctions]

/-- A continuous path of height graphs with fixed endpoints extends to a
relative ambient isotopy when its trace misses a closed fixed set.  No
ambient extension or local constancy is assumed. -/
theorem height_graph_family_ambient {c e : ℝ} (order : c ≤ e)
    (p : Space →L[ℝ] ℝ) (F : Time → Icc c e → Space)
    (continuousF : Continuous (fun z : Time × Icc c e => F z.1 z.2))
    (height : ∀ t x, p (F t x) = (x : ℝ))
    (ends : ∀ t,
      F t ⟨c, left_mem_Icc.mpr order⟩ = F 0 ⟨c, left_mem_Icc.mpr order⟩ ∧
      F t ⟨e, right_mem_Icc.mpr order⟩ = F 0 ⟨e, right_mem_Icc.mpr order⟩)
    (R : Set Space) (closedR : IsClosed R)
    (clear : ∀ t x, F t x ∉ R) :
    AmbientIsotopicFixing (R ∪ {y : Space | p y ≤ c ∨ e ≤ p y})
      (range (F 0)) (range (F 1)) := by
  let fixedSet := R ∪ {y : Space | p y ≤ c ∨ e ≤ p y}
  have nearbyTransport (t : Time) : ∀ᶠ s in 𝓝 t,
      AmbientIsotopicFixing fixedSet (range (F t)) (range (F s)) :=
    height_graphs_nearby_ambient order p F t continuousF height
      (fun s => ⟨(ends s).1.trans (ends t).1.symm, (ends s).2.trans (ends t).2.symm⟩)
      R closedR (clear t)
  let P (t : Time) := AmbientIsotopicFixing fixedSet (range (F 0)) (range (F t))
  have constant : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro t
    filter_upwards [nearbyTransport t] with s transport
    apply propext
    exact ⟨fun hs => hs.trans (relative_isotopy_symm transport),
      fun ht => ht.trans transport⟩
  have equal : P 0 = P 1 := constant.apply_eq_of_preconnectedSpace 0 1
  change P 1
  rw [← equal]
  exact AmbientIsotopicFixing.refl fixedSet (range (F 0))

end
end Trefoil.FixedReturn
