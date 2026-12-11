module

public import KnotRemanence.PolygonEvent

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]

theorem CyclicPolygon.adjacent_intersection_of_independent_triples
    (P : CyclicPolygon I Point3)
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (P.point ∘ q))
    (i : I) (z : Point3)
    (hi : z ∈ segment ℝ (P.point i) (P.point (P.next i)))
    (hj : z ∈ segment ℝ (P.point (P.next i)) (P.point (P.next (P.next i)))) :
    z = P.point (P.next i) := by
  let q : Fin 3 → I := ![i,P.next i,P.next (P.next i)]
  have hq : Function.Injective q := three_indices_injective _ _ _ (P.next_ne i).symm
    (P.next_next_ne i).symm (P.next_ne (P.next i)).symm
  exact independent_adjacent_edges_meet_only_at (P.point ∘ q) (htr q hq)
    (a := 0) (b := 1) (c := 2) (by decide) hi hj

/-- At the crossing time the double point has precisely its two interior
preimages in the union of edge intervals. -/
theorem PolygonCrossingEvent.double_point_fiber
    {P : CyclicPolygon I Point3} {p : ℝ → I → Point3} {τ : ℝ}
    (e : PolygonCrossingEvent P p τ) (hinj : Function.Injective (p τ))
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (p τ ∘ q)) :
    ∃ (z : Point3) (s t : unitInterval),
      (s:ℝ) ∈ Ioo 0 1 ∧ (t:ℝ) ∈ Ioo 0 1 ∧
      ∀ x : I × unitInterval, (P.withPoints (p τ)).edgeEval x = z ↔
        x = (e.left,s) ∨ x = (e.right,t) := by
  let Q := P.withPoints (p τ)
  let i := e.left
  let j := e.right
  have hij : Q.Nonadjacent i j := e.nonadjacent
  obtain ⟨a,b,ha,hb,he⟩ := Q.collision_in_edge_interiors htr hij e.collision
  let s : unitInterval := ⟨a,mem_Icc_of_Ioo ha⟩
  let t : unitInterval := ⟨b,mem_Icc_of_Ioo hb⟩
  let z := Q.edgeEval (i,s)
  have hz : Q.edgeEval (j,t) = z := by
    change AffineMap.lineMap (Q.point j) (Q.point (Q.next j)) b =
      AffineMap.lineMap (Q.point i) (Q.point (Q.next i)) a
    rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module']
    simpa only [add_comm] using he.symm
  refine ⟨z,s,t,ha,hb,?_⟩
  have hAi : z ≠ Q.point i := by
    intro hh
    have h : Q.edgeEval (i,s)-Q.point i = 0 := sub_eq_zero.mpr hh
    rw [Q.edgeEval_sub_vertex] at h
    exact (smul_ne_zero ha.1.ne' (sub_ne_zero.mpr (hinj.ne (Q.next_ne i)))) h
  have hBi : z ≠ Q.point (Q.next i) := by
    intro hh
    have h : Q.edgeEval (i,s)-Q.point (Q.next i) = 0 := sub_eq_zero.mpr hh
    rw [Q.edgeEval_sub_next] at h
    exact (smul_ne_zero (sub_pos.mpr ha.2).ne'
      (sub_ne_zero.mpr (hinj.ne (Q.next_ne i).symm))) h
  have hline (k : I) : Function.Injective
      (AffineMap.lineMap (Q.point k) (Q.point (Q.next k)) : ℝ → Point3) :=
    AffineMap.lineMap_injective ℝ (hinj.ne (Q.next_ne k).symm)
  rintro ⟨k,c⟩
  change Q.edgeEval (k,c) = z ↔ (k,c) = (i,s) ∨ (k,c) = (j,t)
  constructor
  · intro hzc
    by_cases hki : k = i
    · subst k
      exact Or.inl (Prod.ext rfl (Subtype.ext (hline i hzc)))
    by_cases hkj : k = j
    · subst k
      exact Or.inr (Prod.ext rfl (Subtype.ext (hline j (hzc.trans hz.symm))))
    have hA : z ∈ segment ℝ (Q.point i) (Q.point (Q.next i)) :=
      lineMap_mem_segment ℝ _ _ s.property
    have hB : z ∈ segment ℝ (Q.point k) (Q.point (Q.next k)) := by
      rw [← hzc]
      exact lineMap_mem_segment ℝ _ _ c.property
    by_cases h₁ : Q.next i = k
    · subst k
      exact (hBi (Q.adjacent_intersection_of_independent_triples htr i z hA hB)).elim
    by_cases h₂ : Q.next k = i
    · have hb' : z ∈ segment ℝ (Q.point (Q.next k)) (Q.point (Q.next (Q.next k))) := by
        rw [h₂]
        exact hA
      have hb'' := Q.adjacent_intersection_of_independent_triples htr k z hB hb'
      rw [h₂] at hb''
      exact (hAi hb'').elim
    · rcases e.uniqueEdges i k ⟨Ne.symm hki,h₁,h₂⟩ ⟨z,hA,hB⟩ with h | h
      · exact (hkj h.2).elim
      · exact (hij.1 h.1).elim
  · rintro (h | h)
    · rw [h]
    · rw [h]
      exact hz

/-- The crossing is spatially local. For any chosen neighborhoods of its two
interior preimages, a sufficiently small ambient ball meets only those two
parts of the polygon, uniformly for all nearby times. -/
theorem PolygonCrossingEvent.spatial_isolation
    {P : CyclicPolygon I Point3} {p : ℝ → I → Point3} {τ : ℝ}
    (e : PolygonCrossingEvent P p τ) (hp : ∀ i, Continuous (fun t => p t i))
    (hinj : Function.Injective (p τ))
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (p τ ∘ q)) :
    ∃ (z : Point3) (s t : unitInterval),
      (s:ℝ) ∈ Ioo 0 1 ∧ (t:ℝ) ∈ Ioo 0 1 ∧
      (∀ x : I × unitInterval, (P.withPoints (p τ)).edgeEval x = z ↔
        x = (e.left,s) ∨ x = (e.right,t)) ∧
      ∀ U : Set (I × unitInterval), IsOpen U → (e.left,s) ∈ U → (e.right,t) ∈ U →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w in 𝓝 τ, ∀ x : I × unitInterval,
          (P.withPoints (p w)).edgeEval x ∈ Metric.ball z ε → x ∈ U := by
  obtain ⟨z,s,t,hs,ht,hfiber⟩ := e.double_point_fiber hinj htr
  refine ⟨z,s,t,hs,ht,hfiber,fun U hU hi hj => ?_⟩
  let Q := P.withPoints (p τ)
  by_cases hne : Uᶜ.Nonempty
  · have hc : Continuous (fun x : I × unitInterval => dist (Q.edgeEval x) z) :=
      Q.edgeEval_continuous.dist continuous_const
    have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    let δ := dist (Q.edgeEval y) z
    have hδ : 0 < δ := dist_pos.mpr (fun h => hy ((hfiber y).mp h |>.elim
      (fun e' => e'.symm ▸ hi) (fun e' => e'.symm ▸ hj)))
    have hclose (i : I) : ∀ᶠ w in 𝓝 τ, ‖p w i-p τ i‖ < δ/2 := by
      have hh : Continuous (fun w => ‖p w i-p τ i‖) := ((hp i).sub continuous_const).norm
      exact hh.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hδ)
    refine ⟨δ/2,half_pos hδ,?_⟩
    filter_upwards [eventually_all.mpr hclose] with w hw x hx
    by_contra hxu
    have hlow : δ ≤ dist (Q.edgeEval x) z := hmin hxu
    have huniform : dist ((P.withPoints (p w)).edgeEval x) (Q.edgeEval x) ≤ δ/2 := by
      rw [dist_eq_norm]
      change ‖(Q.withPoints (p w)).edgeEval x-Q.edgeEval x‖ ≤ δ/2
      rw [Q.edgeEval_displacement]
      exact (Q.withPoints (p w-Q.point)).norm_edgeEval_le (fun i => (hw i).le) x
    have ht := dist_triangle (Q.edgeEval x) ((P.withPoints (p w)).edgeEval x) z
    rw [dist_comm (Q.edgeEval x) ((P.withPoints (p w)).edgeEval x)] at ht
    have hh : dist ((P.withPoints (p w)).edgeEval x) z < δ/2 := hx
    linarith
  · exact ⟨1,zero_lt_one,Eventually.of_forall (fun _ x _ => by
      by_contra hx
      exact hne ⟨x,hx⟩)⟩

/-- Any repeated value of the singular polygon realization is its marked
double point. In particular the singular map has no other double points. -/
theorem PolygonCrossingEvent.no_other_double_points
    {P : CyclicPolygon I Point3} {p : ℝ → I → Point3} {τ : ℝ}
    (e : PolygonCrossingEvent P p τ) (hinj : Function.Injective (p τ))
    (htr : ∀ q : Fin 3 → I, Function.Injective q → AffineIndependent ℝ (p τ ∘ q)) :
    ∃ z : Point3, ∀ x y : CyclicEdgeDomain P.next,
      (P.withPoints (p τ)).realization x = (P.withPoints (p τ)).realization y →
      x = y ∨ (P.withPoints (p τ)).realization x = z := by
  let Q := P.withPoints (p τ)
  obtain ⟨z,s,t,hs,ht,hfiber⟩ := e.double_point_fiber hinj htr
  have hL : Q.edgeEval (e.left,s) = z := (hfiber _).mpr (Or.inl rfl)
  have hR : Q.edgeEval (e.right,t) = z := (hfiber _).mpr (Or.inr rfl)
  have hline (i : I) : Function.Injective
      (AffineMap.lineMap (Q.point i) (Q.point (Q.next i)) : ℝ → Point3) :=
    AffineMap.lineMap_injective ℝ (hinj.ne (Q.next_ne i).symm)
  have hadd (i : I) (v : unitInterval) :
      Q.edgeEval (i,v) = Q.point i + (v:ℝ) • (Q.point (Q.next i)-Q.point i) := by
    change AffineMap.lineMap _ _ (v:ℝ) = _
    rw [AffineMap.lineMap_apply_module',add_comm]
  have hnext (i : I) (a b : unitInterval)
      (he : Q.edgeEval (i,a) = Q.edgeEval (Q.next i,b)) :
      (Quotient.mk (cyclicEdgeSetoid P.next) (i,a) : CyclicEdgeDomain P.next) =
        Quotient.mk (cyclicEdgeSetoid P.next) (Q.next i,b) := by
    have hz₁ : Q.edgeEval (i,a) ∈ segment ℝ (Q.point i) (Q.point (Q.next i)) :=
      lineMap_mem_segment ℝ _ _ a.property
    have hz₂ : Q.edgeEval (i,a) ∈ segment ℝ (Q.point (Q.next i))
        (Q.point (Q.next (Q.next i))) := by
      rw [he]
      exact lineMap_mem_segment ℝ _ _ b.property
    have hz := Q.adjacent_intersection_of_independent_triples htr i _ hz₁ hz₂
    have ha : a = 1 := Subtype.ext (hline i (by simpa [CyclicPolygon.edgeEval] using hz))
    have hb : b = 0 := Subtype.ext (hline (Q.next i)
      (by simpa [CyclicPolygon.edgeEval] using he.symm.trans hz))
    apply Quotient.sound
    change edgeNormalize P.next (i,a) = edgeNormalize P.next (Q.next i,b)
    subst a b
    simp [edgeNormalize,CyclicPolygon.withPoints,Q]
  have hmark (a b : unitInterval) (he : Q.edgeEval (e.left,a) = Q.edgeEval (e.right,b)) :
      Q.edgeEval (e.left,a) = z := by
    have h₁ := he
    have h₂ := hL.trans hR.symm
    rw [hadd,hadd] at h₁ h₂
    obtain ⟨ha,_⟩ := Q.collision_parameters_unique e.left e.right
      e.transverseDirections (a:ℝ) (b:ℝ) (s:ℝ) (t:ℝ) h₁ h₂
    have hass : a = s := Subtype.ext ha
    rw [hass]
    exact hL
  refine ⟨z,fun x y => Quotient.inductionOn₂ x y ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  change Q.edgeEval (i,a) = Q.edgeEval (j,b) → _ ∨ Q.edgeEval (i,a) = z
  intro he
  by_cases hij : i = j
  · subst j
    have ha : a = b := Subtype.ext (hline i he)
    subst b
    exact Or.inl rfl
  by_cases hi : Q.next i = j
  · subst j
    exact Or.inl (hnext i a b he)
  by_cases hj : Q.next j = i
  · subst i
    exact Or.inl (hnext j b a he.symm).symm
  have ha : Q.edgeEval (i,a) ∈ segment ℝ (Q.point i) (Q.point (Q.next i)) :=
    lineMap_mem_segment ℝ _ _ a.property
  have hb : Q.edgeEval (i,a) ∈ segment ℝ (Q.point j) (Q.point (Q.next j)) := by
    rw [he]
    exact lineMap_mem_segment ℝ _ _ b.property
  rcases e.uniqueEdges i j ⟨hij,hi,hj⟩ ⟨_,ha,hb⟩ with h | h
  · obtain ⟨rfl,rfl⟩ := h
    exact Or.inr (hmark a b he)
  · obtain ⟨rfl,rfl⟩ := h
    exact Or.inr (he.trans (hmark b a he.symm))

end
end KnotRemanence
