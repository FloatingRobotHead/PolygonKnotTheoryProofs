module

public import KnotRemanence.SmallAmbientMotion
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped NNReal
noncomputable section

variable {I E : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem segment_difference_bound (u v : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖s • u - t • v‖ ≤ (s+t)*r := by
  calc
    _ ≤ ‖s • u‖ + ‖t • v‖ := norm_sub_le _ _
    _ = s*‖u‖ + t*‖v‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht]
    _ ≤ (s+t)*r := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)

/-- Uniform positive separation for a nonvanishing function on a compact domain. -/
theorem continuous_norm_lower_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (f : X → E) (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ ‖f x‖ := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.norm.continuousOn
  exact ⟨‖f a‖,norm_pos_iff.mpr (hn a),fun x => ha (mem_univ x)⟩

theorem CyclicPolygon.edgeEval_sub_vertex (P : CyclicPolygon I E) (i : I) (s : unitInterval) :
    P.edgeEval (i,s) - P.point i = (s:ℝ) • (P.point (P.next i)-P.point i) := by
  simp only [CyclicPolygon.edgeEval,AffineMap.lineMap_apply_module,sub_smul,one_smul,smul_sub]
  abel

theorem CyclicPolygon.edgeEval_sub_next (P : CyclicPolygon I E) (i : I) (s : unitInterval) :
    P.edgeEval (i,s) - P.point (P.next i) = (1-(s:ℝ)) • (P.point i-P.point (P.next i)) := by
  simp only [CyclicPolygon.edgeEval,AffineMap.lineMap_apply_module,sub_smul,one_smul,smul_sub]
  abel

theorem CyclicPolygon.edgeEval_sub_same (P : CyclicPolygon I E) (i : I) (s t : unitInterval) :
    P.edgeEval (i,s) - P.edgeEval (i,t) = ((s:ℝ)-(t:ℝ)) • (P.point (P.next i)-P.point i) := by
  rw [← sub_sub_sub_cancel_right _ _ (P.point i),P.edgeEval_sub_vertex,P.edgeEval_sub_vertex,sub_smul]

theorem CyclicPolygon.edgeEval_sub_adjacent (P : CyclicPolygon I E) (i : I)
    (s t : unitInterval) :
    P.edgeEval (i,s) - P.edgeEval (P.next i,t) =
      (1-(s:ℝ)) • (P.point i-P.point (P.next i)) -
        (t:ℝ) • (P.point (P.next (P.next i))-P.point (P.next i)) := by
  rw [← sub_sub_sub_cancel_right _ _ (P.point (P.next i)),P.edgeEval_sub_next,P.edgeEval_sub_vertex]

theorem CyclicPolygon.edgeEval_displacement (P : CyclicPolygon I E) (q : I → E)
    (x : I × unitInterval) :
    (P.withPoints q).edgeEval x - P.edgeEval x = (P.withPoints (q-P.point)).edgeEval x := by
  simp only [CyclicPolygon.edgeEval,AffineMap.lineMap_apply_module,CyclicPolygon.withPoints,
    Pi.sub_apply,smul_sub]
  abel

theorem CyclicPolygon.norm_edgeEval_le (P : CyclicPolygon I E) {r : ℝ}
    (hr : ∀ i, ‖P.point i‖ ≤ r) (x : I × unitInterval) : ‖P.edgeEval x‖ ≤ r := by
  change ‖AffineMap.lineMap _ _ (x.2:ℝ)‖ ≤ r
  rw [AffineMap.lineMap_apply_module]
  calc
    _ ≤ ‖(1-(x.2:ℝ)) • P.point x.1‖ + ‖(x.2:ℝ) • P.point (P.next x.1)‖ := norm_add_le _ _
    _ = (1-(x.2:ℝ))*‖P.point x.1‖ + (x.2:ℝ)*‖P.point (P.next x.1)‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr x.2.property.2),abs_of_nonneg x.2.property.1]
    _ ≤ r := by
      have h := add_le_add (mul_le_mul_of_nonneg_left (hr x.1) (sub_nonneg.mpr x.2.property.2))
        (mul_le_mul_of_nonneg_left (hr (P.next x.1)) x.2.property.1)
      linarith

/-- Even a straight corner is allowed. Simplicity excludes the two incident
edges pointing along the same ray from their common vertex. -/
theorem CyclicPolygon.adjacent_direction_lower (P : CyclicPolygon I E)
    (hp : P.HasSimpleEdges) (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      c*(a+b) ≤ ‖a • (P.point i-P.point (P.next i)) -
        b • (P.point (P.next (P.next i))-P.point (P.next i))‖ := by
  let u := P.point i-P.point (P.next i)
  let v := P.point (P.next (P.next i))-P.point (P.next i)
  let f (w : unitInterval) : E := (w:ℝ) • u - (1-(w:ℝ)) • v
  have hf : Continuous f := (continuous_subtype_val.smul continuous_const).sub
    ((continuous_const.sub continuous_subtype_val).smul continuous_const)
  have hn (w : unitInterval) : f w ≠ 0 := by
    intro hz
    let t : unitInterval := ⟨1-(w:ℝ),sub_nonneg.mpr w.property.2,by linarith [w.property.1]⟩
    have hw : P.edgeEval (i,t) = P.edgeEval (P.next i,t) := by
      apply sub_eq_zero.mp
      rw [P.edgeEval_sub_adjacent]
      change (1-(1-(w:ℝ))) • u - (1-(w:ℝ)) • v = 0
      have he : 1-(1-(w:ℝ)) = (w:ℝ) := by ring
      rw [he]
      exact hz
    have h₁ := lineMap_mem_segment ℝ (P.point i) (P.point (P.next i)) t.property
    have h₂ := lineMap_mem_segment ℝ (P.point (P.next i)) (P.point (P.next (P.next i))) t.property
    change P.edgeEval (i,t) ∈ _ at h₁
    change P.edgeEval (P.next i,t) ∈ _ at h₂
    rw [← hw] at h₂
    have he : P.edgeEval (i,t) = P.point (P.next i) :=
      ((hp.2 i (P.next i) (P.next_ne i).symm _ h₁ h₂).resolve_right
        (fun h => P.next_next_ne i h.1)).2
    have hu : u ≠ 0 := sub_ne_zero.mpr (hp.1.ne (P.next_ne i).symm)
    have hv : v ≠ 0 := sub_ne_zero.mpr (hp.1.ne (P.next_ne (P.next i)))
    have hwu : (w:ℝ) • u = 0 := by
      have h := P.edgeEval_sub_next i t
      rw [he,sub_self] at h
      have ht : 1-(t:ℝ) = (w:ℝ) := by change 1-(1-(w:ℝ)) = _; ring
      rwa [ht,eq_comm] at h
    have htv : (t:ℝ) • v = 0 := by
      have h := P.edgeEval_sub_vertex (P.next i) t
      rwa [← hw,he,sub_self,eq_comm] at h
    have hw0 := (smul_eq_zero.mp hwu).resolve_right hu
    have ht0 := (smul_eq_zero.mp htv).resolve_right hv
    change 1-(w:ℝ) = 0 at ht0
    linarith
  obtain ⟨c,hc,hc'⟩ := continuous_norm_lower_bound f hf hn
  refine ⟨c,hc,fun a b ha hb => ?_⟩
  by_cases hab : a+b = 0
  · rw [hab,mul_zero]
    exact norm_nonneg _
  have hpos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  let w : unitInterval := ⟨a/(a+b),div_nonneg ha hpos.le,(div_le_one hpos).2 (by linarith)⟩
  have he : (a+b) • f w = a • u - b • v := by
    have h₁ : (a+b) * (w:ℝ) = a := by change (a+b)*(a/(a+b)) = _; field_simp
    have h₂ : (a+b) * (1-(w:ℝ)) = b := by rw [mul_sub,mul_one,h₁]; ring
    simp only [f,smul_sub,smul_smul,h₁,h₂]
  calc
    c*(a+b) = (a+b)*c := mul_comm _ _
    _ ≤ (a+b)*‖f w‖ := mul_le_mul_of_nonneg_left (hc' w) hpos.le
    _ = ‖a • u - b • v‖ := by rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hpos]

theorem CyclicPolygon.same_edge_displacement_bound (P : CyclicPolygon I E)
    (hp : P.HasSimpleEdges) (i : I) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : I → E) (r : ℝ), 0 ≤ r → (∀ j, ‖d j‖ ≤ r) →
      ∀ s t : unitInterval, ‖(P.withPoints d).edgeEval (i,s) -
        (P.withPoints d).edgeEval (i,t)‖ ≤ C*r*‖P.edgeEval (i,s)-P.edgeEval (i,t)‖ := by
  let l := ‖P.point (P.next i)-P.point i‖
  have hl : 0 < l := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.1.ne (P.next_ne i)))
  refine ⟨2/l,div_pos (by norm_num) hl,fun d r hr hd s t => ?_⟩
  have h : ‖d (P.next i)-d i‖ ≤ 2*r := by
    have := (norm_sub_le (d (P.next i)) (d i)).trans (add_le_add (hd _) (hd _))
    linarith
  rw [(P.withPoints d).edgeEval_sub_same,P.edgeEval_sub_same,norm_smul,norm_smul]
  change _ ≤ 2/l*r*(‖(s:ℝ)-(t:ℝ)‖*l)
  calc
    ‖(s:ℝ)-(t:ℝ)‖ * ‖d (P.next i)-d i‖ ≤ ‖(s:ℝ)-(t:ℝ)‖ * (2*r) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by field_simp

theorem CyclicPolygon.adjacent_displacement_bound (P : CyclicPolygon I E)
    (hp : P.HasSimpleEdges) (i : I) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : I → E) (r : ℝ), 0 ≤ r → (∀ j, ‖d j‖ ≤ r) →
      ∀ s t : unitInterval, ‖(P.withPoints d).edgeEval (i,s) -
        (P.withPoints d).edgeEval (P.next i,t)‖ ≤
          C*r*‖P.edgeEval (i,s)-P.edgeEval (P.next i,t)‖ := by
  obtain ⟨c,hc,hc'⟩ := P.adjacent_direction_lower hp i
  refine ⟨2/c,div_pos (by norm_num) hc,fun d r hr hd s t => ?_⟩
  have h (a b : I) : ‖d a-d b‖ ≤ 2*r := by
    have := (norm_sub_le (d a) (d b)).trans (add_le_add (hd a) (hd b))
    linarith
  have hdisp := (P.withPoints d).edgeEval_sub_adjacent i s t
  change (P.withPoints d).edgeEval (i,s) - (P.withPoints d).edgeEval (P.next i,t) = _ at hdisp
  rw [hdisp,P.edgeEval_sub_adjacent]
  change ‖(1-(s:ℝ)) • (d i-d (P.next i)) -
    (t:ℝ) • (d (P.next (P.next i))-d (P.next i))‖ ≤ _
  have hc'' := hc' (1-(s:ℝ)) (t:ℝ) (sub_nonneg.mpr s.property.2) t.property.1
  calc
    _ ≤ (1-(s:ℝ)+(t:ℝ))*(2*r) :=
      segment_difference_bound _ _ (sub_nonneg.mpr s.property.2) t.property.1 (h _ _) (h _ _)
    _ = (2/c*r)*(c*(1-(s:ℝ)+(t:ℝ))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc'' (mul_nonneg (div_nonneg (by norm_num) hc.le) hr)

theorem CyclicPolygon.disjoint_edge_displacement_bound (P : CyclicPolygon I E)
    (hp : P.HasSimpleEdges) (i j : I) (hij : i ≠ j)
    (hni : P.next i ≠ j) (hnj : P.next j ≠ i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : I → E) (r : ℝ), 0 ≤ r → (∀ k, ‖d k‖ ≤ r) →
      ∀ s t : unitInterval, ‖(P.withPoints d).edgeEval (i,s) -
        (P.withPoints d).edgeEval (j,t)‖ ≤ C*r*‖P.edgeEval (i,s)-P.edgeEval (j,t)‖ := by
  let f (x : unitInterval × unitInterval) := P.edgeEval (i,x.1) - P.edgeEval (j,x.2)
  have hf : Continuous f := (P.edgeEval_continuous.comp (continuous_const.prodMk continuous_fst)).sub
    (P.edgeEval_continuous.comp (continuous_const.prodMk continuous_snd))
  have hn (x : unitInterval × unitInterval) : f x ≠ 0 := by
    intro hz
    have he : P.edgeEval (i,x.1) = P.edgeEval (j,x.2) := sub_eq_zero.mp hz
    have hi : P.edgeEval (i,x.1) ∈ segment ℝ (P.point i) (P.point (P.next i)) :=
      lineMap_mem_segment ℝ _ _ x.1.property
    have hj : P.edgeEval (j,x.2) ∈ segment ℝ (P.point j) (P.point (P.next j)) :=
      lineMap_mem_segment ℝ _ _ x.2.property
    rw [← he] at hj
    exact (hp.2 i j hij _ hi hj).elim (fun h => hni h.1) (fun h => hnj h.1)
  obtain ⟨c,hc,hc'⟩ := continuous_norm_lower_bound f hf hn
  refine ⟨2/c,div_pos (by norm_num) hc,fun d r hr hd s t => ?_⟩
  calc
    _ ≤ ‖(P.withPoints d).edgeEval (i,s)‖ + ‖(P.withPoints d).edgeEval (j,t)‖ := norm_sub_le _ _
    _ ≤ r+r := add_le_add ((P.withPoints d).norm_edgeEval_le hd _) ((P.withPoints d).norm_edgeEval_le hd _)
    _ = 2/c*r*c := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc' (s,t)) (mul_nonneg (div_nonneg (by norm_num) hc.le) hr)

/-- On a simple polygon the Lipschitz norm of an interpolated displacement is
bounded by a constant depending only on the polygon times the vertex displacement. -/
theorem CyclicPolygon.relative_displacement_bound (P : CyclicPolygon I E)
    (hp : P.HasSimpleEdges) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : I → E) (r : ℝ), 0 ≤ r →
      (∀ i, ‖q i-P.point i‖ ≤ r) → ∀ x y : CyclicEdgeDomain P.next,
      ‖((P.withPoints q).realization x-P.realization x)-
        ((P.withPoints q).realization y-P.realization y)‖ ≤
        C*r*‖P.realization x-P.realization y‖ := by
  classical
  have hpair (i j : I) : ∃ C : ℝ, 0 < C ∧ ∀ (d : I → E) (r : ℝ), 0 ≤ r →
      (∀ k, ‖d k‖ ≤ r) → ∀ s t : unitInterval, ‖(P.withPoints d).edgeEval (i,s) -
        (P.withPoints d).edgeEval (j,t)‖ ≤ C*r*‖P.edgeEval (i,s)-P.edgeEval (j,t)‖ := by
    by_cases hij : i = j
    · subst j
      exact P.same_edge_displacement_bound hp i
    by_cases hni : P.next i = j
    · subst j
      exact P.adjacent_displacement_bound hp i
    by_cases hnj : P.next j = i
    · subst i
      obtain ⟨C,hC,h⟩ := P.adjacent_displacement_bound hp j
      exact ⟨C,hC,fun d r hr hd s t => by
        rw [norm_sub_rev ((P.withPoints d).edgeEval (P.next j,s)),
          norm_sub_rev (P.edgeEval (P.next j,s))]
        exact h d r hr hd t s⟩
    · exact P.disjoint_edge_displacement_bound hp i j hij hni hnj
  choose c hc hbound using fun k : I × I => hpair k.1 k.2
  let C := 1 + ∑ k : I × I, c k
  have hsum : 0 ≤ ∑ k : I × I, c k :=
    Finset.sum_nonneg (fun k _ => (hc k).le)
  have hC (k : I × I) : c k ≤ C := by
    have h := Finset.single_le_sum (f := c) (fun k _ => (hc k).le) (Finset.mem_univ k)
    change c k ≤ 1 + ∑ k : I × I, c k
    linarith
  refine ⟨C,by change 0 < 1 + _; linarith,fun q r hr hd x y => ?_⟩
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨i,s⟩ ⟨j,t⟩
  change ‖((P.withPoints q).edgeEval (i,s)-P.edgeEval (i,s))-
    ((P.withPoints q).edgeEval (j,t)-P.edgeEval (j,t))‖ ≤
      C*r*‖P.edgeEval (i,s)-P.edgeEval (j,t)‖
  rw [P.edgeEval_displacement,P.edgeEval_displacement]
  apply (hbound (i,j) (q-P.point) r hr hd s t).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC _) hr) (norm_nonneg _)

theorem CyclicPolygon.ambientRelated_of_nearby_vertices
    (P : CyclicPolygon I (Fin 3 → ℝ)) (hp : P.HasSimpleEdges) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : I → Fin 3 → ℝ, (∀ i, ‖q i-P.point i‖ ≤ ε) →
      AmbientRelated P.realization (P.withPoints q).realization := by
  obtain ⟨C,hC,h⟩ := P.relative_displacement_bound hp
  let ε := 1/(2*C)
  have hε : 0 < ε := one_div_pos.mpr (mul_pos (by norm_num) hC)
  refine ⟨ε,hε,fun q hq => ?_⟩
  apply P.ambientRelated_of_relative_displacement hp q (k := ⟨1/2,by norm_num⟩) (by change (1/2:ℝ) < (1:ℝ); norm_num)
  intro x y
  have he : C*ε = 1/2 := by dsimp [ε]; field_simp
  have hxy := h q ε hε.le hq x y
  rw [he] at hxy
  exact hxy

/-- Along a continuous path of simple polygons the endpoint embeddings are
ambient isotopic. This applies also at harmless coplanarity events. -/
theorem CyclicPolygon.ambientRelated_of_simple_motion
    (P : CyclicPolygon I (Fin 3 → ℝ)) (p : unitInterval → I → Fin 3 → ℝ)
    (hp : ∀ i, Continuous (fun t => p t i))
    (hs : ∀ t, (P.withPoints (p t)).HasSimpleEdges) :
    AmbientRelated (P.withPoints (p 0)).realization (P.withPoints (p 1)).realization := by
  let R (t : unitInterval) := (P.withPoints (p t)).realization
  let S (t : unitInterval) : Prop := AmbientRelated (R 0) (R t)
  have hlocal : IsLocallyConstant S := IsLocallyConstant.iff_eventually_eq _ |>.2 (by
    intro t
    obtain ⟨ε,hε,h⟩ := (P.withPoints (p t)).ambientRelated_of_nearby_vertices (hs t)
    have hclose (i : I) : ∀ᶠ s in 𝓝 t, ‖p s i-p t i‖ ≤ ε := by
      have hcont : Continuous (fun s => ‖p s i-p t i‖) := ((hp i).sub continuous_const).norm
      have hlt : ‖p t i-p t i‖ < ε := by simpa
      exact ((hcont.continuousAt).eventually_lt continuousAt_const hlt).mono (fun _ hx => hx.le)
    filter_upwards [eventually_all.mpr hclose] with s hnear
    have hrel : AmbientRelated (R t) (R s) := h (p s) hnear
    exact propext ⟨fun h => ambientRelated_trans h (ambientRelated_symm hrel),
      fun h => ambientRelated_trans h hrel⟩)
  change S 1
  rw [hlocal.apply_eq_of_preconnectedSpace 1 0]
  exact ambientRelated_refl _

end
end KnotRemanence
