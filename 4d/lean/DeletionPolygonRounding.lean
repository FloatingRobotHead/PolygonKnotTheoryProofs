import SpatialRoundedPolygon
import KnotRemanence.CutCollisionExhaustion
namespace KnotRemanence.PolygonRounding
open Set Filter Topology Classical
open scoped ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable (P : CyclicPolygon I Point3) (N : Point3) (j : Fin 3)

/-- Selected cut and all candidate crossing visits in the polygon clock. -/
def marks (a : I) (c : ℝ) : Finset ℝ := insert c (P.projectedVisitSet a N)

theorem mark_in_edge (a : I) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) (Fintype.card I : ℝ)⁻¹)
    {t : ℝ} (ht : t ∈ marks P N a c) : ∃ i s, s ∈ Ioo (0:ℝ) 1 ∧ t = P.edgeTime a i s := by
  rcases Finset.mem_insert.mp ht with rfl|ht
  · refine ⟨a,(Fintype.card I : ℝ)*t,⟨mul_pos P.card_pos_real hc.1,?_⟩,?_⟩
    · have e := mul_lt_mul_of_pos_left hc.2 P.card_pos_real
      simpa [P.card_pos_real.ne'] using e
    · rw [P.edgeTime_start,mul_div_cancel_left₀ _ P.card_pos_real.ne']
  · change t ∈ Finset.image _ _ at ht
    obtain ⟨⟨i,k⟩,h,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨i,_,(Finset.mem_filter.mp h).2.2,rfl⟩

/-- A smooth embedded spatial representative of the closed projected polygon. The
same increasing polygon clock works throughout. Every projected collision, not
only a listed one, is preserved in both directions. Germs of the entire spatial
curve are unchanged at the actual cut and every candidate crossing visit. -/
structure RoundedClosed (a : I) (c : ℝ) where
  motion : AmbientIsotopy PullSpace
  f : ℝ → PullSpace
  endpoint : ∀ t, motion.homeomorph 1 (P.periodicParam a t) = f t
  periodic : Function.Periodic f 1
  smooth : ContDiff ℝ ∞ f
  regular : ∀ t, deriv (pullProjection ∘ f) t ≠ 0
  embeddingOnPeriod : InjOn f (Ico 0 1)
  fibers : ∀ s t, pullProjection (f s) = pullProjection (f t) ↔
    axialProject N j (P.periodicParam a s) = axialProject N j (P.periodicParam a t)
  germs : ∀ t ∈ marks P N a c, f =ᶠ[𝓝 t] P.axialParam a N j

theorem round_at_cut (g : P.RegularAxialProjection N j) (hj : N j ≠ 0)
    (simple : P.HasSimpleEdges) (a : I) (c : ℝ) (hc : c ∈ Ioo 0 (Fintype.card I : ℝ)⁻¹) :
    Nonempty (RoundedClosed P N j a c) := by
  let K : Set Plane := shadow P N j a '' (marks P N a c : Set ℝ)
  have avoids (v : I) : vertex P N j v ∉ K := by
    rintro ⟨t,ht,e⟩
    obtain ⟨i,s,hs,rfl⟩ := mark_in_edge P N a hc ht
    rw [shadow_edge P N j a i (Ioo_subset_Icc_self hs)] at e
    rcases (vertex_eq_edge_iff P N j g hj v i s).mp e.symm with h | h
    · exact hs.1.ne' h.2
    · exact hs.2.ne h.2
  obtain ⟨H,B,pr,⟨V,hV,sub,fixed⟩,sm,rg⟩ :=
    round_space P N j g hj a K (((marks P N a c).finite_toSet.image _).isClosed) avoids
  let f (t : ℝ) := H.homeomorph 1 (P.axialParam a N j t)
  have cont : Continuous (P.axialParam a N j) :=
    (axialLongLinear N j).toContinuousLinearMap.continuous.comp (P.periodicParam_continuous a)
  refine ⟨⟨(axialLongFrame N j).trans H,f,fun t => ?_,fun t => ?_,sm,rg,?_,?_,?_⟩⟩
  · change H.homeomorph 1 ((axialLongFrame N j).homeomorph 1 _) = _
    rw [axialLongFrame_linear hj]; rfl
  · exact congrArg (fun x => H.homeomorph 1 (axialLongLinear N j x)) (P.periodicParam_periodic a t)
  · intro s hs t ht eq
    apply P.periodicParam_injOn a simple hs ht
    apply ((axialLongFrame N j).homeomorph 1).injective
    simpa only [axialLongFrame_linear hj,CyclicPolygon.axialParam] using (H.homeomorph 1).injective eq
  · intro s t
    change pullProjection (H.homeomorph 1 _) = pullProjection (H.homeomorph 1 _) ↔ _
    rw [pr,pr,(B.homeomorph 1).injective.eq_iff]
    exact axialLongLinear_same_fibers hj _ _
  · intro t ht
    have hit : shadow P N j a t ∈ V := sub ⟨t,ht,rfl⟩
    filter_upwards [(pullProjection_continuous.comp cont).continuousAt (hV.mem_nhds hit)] with u hu
    exact fixed 1 _ hu

/-- Instantiate at any deletion state and the very cut selected by the project;
no extra input on corner charts, smoothness, disjointness or crossings. -/
theorem regular_deletion_rounding {n r : ℕ} (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hrot : D.next = finRotate n) (p : ℝ → Fin n → Point3)
    (hp : ∀ i, Continuous (fun t => p t i)) (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hgp : VertexGeneralPosition (p t)) (hreg : D.RegularGaussSlice p hp N j hj t)
    (x : Cube r) (a : D.Retained x) :
    let Q := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    ∀ cut : PolygonLongCut Q a N j, Nonempty (RoundedClosed Q N j a cut.cut) := by
  intro Q cut
  exact round_at_cut Q N j (hreg.deletion_projection D hn hrot p hp N j hj t x) hj
    ((numberedPolygon (show 3 ≤ n by omega) (p t)).delete_simple_edges hgp D hrot (by simpa using hn) x)
    a cut.cut cut.cut_mem

#print axioms round_space
#print axioms round_at_cut
#print axioms regular_deletion_rounding
end
end KnotRemanence.PolygonRounding
