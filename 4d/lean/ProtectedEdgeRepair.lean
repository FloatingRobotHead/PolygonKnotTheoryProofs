import RelativePlaneGerms
import CompactChartMotion
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric CompactChartMotion
noncomputable section

/-- If a compact embedded parametrized edge agrees with an axis near its
marked tip, the same condition holds on an ambient neighborhood of the tip
for every point of that edge. -/
theorem localize_compact_edge {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (γ : I → ProjectionPlane) (hγ : Continuous γ) (inj : Function.Injective γ) (i : I)
    {P : ProjectionPlane → Prop} (germ : ∀ᶠ t in 𝓝 i, P (γ t)) :
    ∀ᶠ x in 𝓝 (γ i), x ∈ range γ → P x := by
  obtain ⟨O,sub,op,hi⟩ := mem_nhds_iff.mp germ
  have outside := op.isClosed_compl.isCompact.image hγ
  have exclude : γ i ∉ γ '' Oᶜ := by
    rintro ⟨j,hj,eq⟩
    exact hj ((inj eq).symm ▸ hi)
  filter_upwards [outside.isClosed.isOpen_compl.mem_nhds exclude] with x hx η
  obtain ⟨j,rfl⟩ := η
  exact sub (by by_contra bad;exact hx ⟨j,bad,rfl⟩)

/-- Correct a transverse branch in an arbitrary planar edge chart. All points
of the protected set, including the whole incoming edge, stay fixed throughout
the isotopy. The modification is supported in the requested neighborhood. -/
theorem repair_in_edge_chart (C : OpenPartialHomeomorph ProjectionPlane ProjectionPlane)
    (origin : (0:ProjectionPlane) ∈ C.source) (f g : ℝ → ProjectionPlane) {v w : ProjectionPlane}
    (df : HasStrictDerivAt f v 0) (dg : HasStrictDerivAt g w 0) (f0 : f 0=0) (g0 : g 0=0)
    (orient : 0<v.2*w.2) {u K : Set ProjectionPlane} (hu : u∈𝓝 (C 0))
    (edge : ∀ᶠ x in 𝓝 (C 0), x∈K → ∃ z ∈ C.source, z.2=0 ∧ C z=x) :
    ∃ H : AmbientIsotopy ProjectionPlane, (∀ᶠ t in 𝓝 (0:ℝ), H.homeomorph 1 (C (f t)) = C (g t)) ∧
      ∀ t x, x∉u ∨ x∈K → H.homeomorph t x=x := by
  have c := C.continuousAt origin
  have loc := inter_mem (C.open_source.mem_nhds origin) (c.preimage_mem_nhds (inter_mem hu edge))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp loc
  let q : Set ProjectionPlane := closedBall 0 (r/2)
  have inc : q ⊆ ball 0 r := Metric.closedBall_subset_ball (by linarith)
  have work : ball (0:ProjectionPlane) (r/2) ∈ 𝓝 0 := ball_mem_nhds _ (by linarith)
  obtain ⟨A,branches,fixed⟩ := repair_transverse_axis f g df dg f0 g0 orient work
  have keep : Supported A q := fun t x hx => fixed t x (Or.inl (fun ball => hx (Metric.ball_subset_closedBall ball)))
  have inside : q ⊆ C.source := fun _ hx => (sub (inc hx)).1
  let H := transplant C A q (isCompact_closedBall ..) inside keep
  refine ⟨H,?_,?_⟩
  · have tend : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f0] using df.hasDerivAt.continuousAt.tendsto
    filter_upwards [branches,tend.eventually (C.open_source.mem_nhds origin)] with t hm hs
    exact (transplant_on C A q (isCompact_closedBall ..) inside keep 1 hs).trans (congrArg C hm)
  · intro t x hx
    by_cases hit : x ∈ C '' q
    · obtain ⟨z,hz,rfl⟩ := hit
      have ok := (sub (inc hz)).2
      have member : C z ∈ K := hx.resolve_left (fun no => no ok.1)
      obtain ⟨a,ha,haxis,eq⟩ := ok.2 member
      have id := C.injOn ha (inside hz) eq
      subst a
      rw [show H.homeomorph t (C z) = C (A.homeomorph t z) from
        transplant_on C A q (isCompact_closedBall ..) inside keep t (inside hz),fixed t z (Or.inr haxis)]
    · exact transplant_off C A q (isCompact_closedBall ..) inside keep t hit

#print axioms repair_in_edge_chart
end
end KnotRemanence.MarkedPlane
